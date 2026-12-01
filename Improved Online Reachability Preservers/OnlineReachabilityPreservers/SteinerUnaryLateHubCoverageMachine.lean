import OnlineReachabilityPreservers.SteinerUnaryLateHubPurchaseMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphReachBatchMachine
import OnlineReachabilityPreservers.SteinerUnarySccQuotientFrameMachine

/-! Check whether the current hub purchases already serve the next original request. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HubCoverageArc (n : ℕ) := Fin n × Fin n
private abbrev HubCoverageSymbol := SteinerGraphSeedStartSymbol
private abbrev HubCoverageWord := List HubCoverageSymbol
private abbrev HubCoverageFrame := steinerUnarySccQuotientFrameMachine
private abbrev HubCoverageReach := steinerUnaryGraphReachBatchMachine

/-- The native query flag for the current purchases is exactly the check in the late-arrival rule. -/
theorem steinerUnaryLateHubCoverageAnswer {n : ℕ} (graph admitted : List (HubCoverageArc n)) (hubs : Finset (Fin n))
    (request : HubCoverageArc n) :
    let legs := hitRequests graph.toFinset hubs admitted
    let purchases := steinerUnaryLateHubPurchaseRows graph (legs.map Prod.fst) (legs.map Prod.snd)
    steinerUnaryGraphReachBatchAnswer purchases [request]=
      [steinerGraphSeedWordSymbol (some (decide (request.1 ∈ reaches (hubPreserver graph.toFinset hubs admitted) request.2)))] := by
  intro legs purchases
  simp only [steinerUnaryGraphReachBatchAnswer,List.map_cons,List.map_nil]
  have exactSet : purchases.toFinset=hubPreserver graph.toFinset hubs admitted :=
    steinerUnaryLateHubPurchaseRows_hit graph admitted hubs
  simp only [exactSet]

private instance : Fintype HubCoverageSymbol := HubCoverageReach.Γk₀Fin
private instance : Fintype HubCoverageFrame.Λ := HubCoverageFrame.ΛFin
private instance : Fintype HubCoverageFrame.σ := HubCoverageFrame.σFin
private instance : Fintype HubCoverageReach.Λ := HubCoverageReach.ΛFin
private instance : Fintype HubCoverageReach.σ := HubCoverageReach.σFin

private inductive HubCoverageLabel where
  | frame (state : HubCoverageFrame.Λ)
  | reach (state : HubCoverageReach.Λ)
  | finish
  deriving Fintype

private abbrev HubCoverageRegister := HubCoverageFrame.σ × HubCoverageReach.σ
private abbrev HubCoverageCode := StackMachineTag.Program (Fin 43) HubCoverageSymbol HubCoverageLabel HubCoverageRegister
private def hubCoverageInitial : HubCoverageRegister := (HubCoverageFrame.initialState,HubCoverageReach.initialState)

private def hubCoverageFramePorts (p : Fin 6) : Fin 43 := ![38,39,3,40,41,42] p
private def hubCoverageFrameSlots : Fin 6 ↪ Fin 43 where
  toFun := hubCoverageFramePorts
  inj' := by
    change ∀ a b : Fin 6, hubCoverageFramePorts a=hubCoverageFramePorts b → a=b
    decide
private def hubCoverageReachSlots : Fin 38 ↪ Fin 43 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 43 → ℕ) same)

private def hubCoverageFrameTag : StackMachineTag HubCoverageSymbol HubCoverageSymbol
    HubCoverageFrame.Λ HubCoverageLabel HubCoverageFrame.σ HubCoverageRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (state,HubCoverageReach.initialState)
  readRegister := Prod.fst
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl
private def hubCoverageReachTag : StackMachineTag HubCoverageSymbol HubCoverageSymbol
    HubCoverageReach.Λ HubCoverageLabel HubCoverageReach.σ HubCoverageRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (HubCoverageFrame.initialState,state)
  readRegister := Prod.snd
  writeLabel := .reach
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hubCoverageProgram : HubCoverageLabel → HubCoverageCode
  | .frame state => StackIndexEmbedding.statement hubCoverageFrameSlots <|
      hubCoverageFrameTag.returningStatement (.reach HubCoverageReach.main) (HubCoverageFrame.m state)
  | .reach state => StackIndexEmbedding.statement hubCoverageReachSlots <|
      hubCoverageReachTag.returningStatement .finish (HubCoverageReach.m state)
  | .finish => halt

/-- Test chronological requests using only the purchased original edges, with the full vertex dimension. -/
abbrev steinerUnaryLateHubCoverageMachine : FinTM2 where
  K := Fin 43
  k₀ := 0
  k₁ := 37
  Γ _ := HubCoverageSymbol
  Λ := HubCoverageLabel
  σ := HubCoverageRegister
  main := .frame HubCoverageFrame.main
  initialState := hubCoverageInitial
  m := hubCoverageProgram

private abbrev HubCoverageHost := steinerUnaryLateHubCoverageMachine
private abbrev HubCoverageTapes := Fin 43 → HubCoverageWord
private structure HubCoverageFields where
  queue : HubCoverageWord := []
  raw : HubCoverageWord := []
  answer : HubCoverageWord := []
  archive : HubCoverageWord := []
  bought : HubCoverageWord := []
  original : HubCoverageWord := []

private def hubCoverageTapes (f : HubCoverageFields) : HubCoverageTapes := fun p =>
  if p=0 then f.queue else if p=3 then f.raw else if p=37 then f.answer else if p=38 then f.archive
  else if p=39 then f.bought else if p=40 then f.original else []
private def hubCoverageCfg (label : Option HubCoverageLabel) (f : HubCoverageFields) : HubCoverageHost.Cfg :=
  ⟨label,hubCoverageInitial,hubCoverageTapes f⟩
private abbrev HubCoverageRun (first last : HubCoverageHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime HubCoverageHost.step first (some last) ticks

/-- Supply the reversed original graph, the bare purchased rows, and the delimited query word. -/
def steinerUnaryLateHubCoverageStart (archive bought queue : HubCoverageWord) : HubCoverageHost.Cfg :=
  hubCoverageCfg (some HubCoverageHost.main) {archive,bought,queue}

/-- Return the original archives, the reachability flags, and the untouched query continuation. -/
def steinerUnaryLateHubCoverageHalted (archive bought original raw answer suffix : HubCoverageWord) : HubCoverageHost.Cfg :=
  hubCoverageCfg none {archive,bought,original,raw,answer,queue := suffix}

private def hubCoverageThen {first middle last : HubCoverageHost.Cfg} {x y : ℕ}
    (before : HubCoverageRun first middle x) (after : HubCoverageRun middle last y) :
    HubCoverageRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem hubCoverageFrameTapes (f : HubCoverageFields) (t : Fin 6 → HubCoverageWord)
    (used : ∀ i, t i=hubCoverageTapes f (hubCoverageFrameSlots i)) :
    StackIndexEmbedding.tapesAt hubCoverageFrameSlots (fun i => (t i).map id)
      (hubCoverageTapes {queue := f.queue,answer := f.answer})=hubCoverageTapes f := by
  apply StackIndexEmbedding.tapesAt_map_id _ _ _ _ used
  intro p outside
  simp only [hubCoverageTapes,show p≠3 from (outside 2).symm,show p≠38 from (outside 0).symm,
    show p≠39 from (outside 1).symm,show p≠40 from (outside 3).symm,ite_false]

private theorem hubCoverageReachTapes (f : HubCoverageFields) (t : Fin 38 → HubCoverageWord)
    (used : ∀ i, t i=hubCoverageTapes f (hubCoverageReachSlots i)) :
    StackIndexEmbedding.tapesAt hubCoverageReachSlots (fun i => (t i).map id)
      (hubCoverageTapes {archive := f.archive,bought := f.bought,original := f.original})=hubCoverageTapes f := by
  apply StackIndexEmbedding.tapesAt_map_id _ _ _ _ used
  intro p outside
  simp only [hubCoverageTapes,show p≠0 from (outside 0).symm,show p≠3 from (outside 3).symm,
    show p≠37 from (outside 37).symm,ite_false]

private noncomputable def hubCoverageFrameRun {n : ℕ} (graph bought : List (HubCoverageArc n)) (queue : HubCoverageWord) :
    let archive := (steinerUnarySccConnectorGraphWord graph).reverse
    let selected := encodeSteinerUnaryCutRowStream bought
    let raw := steinerUnarySccConnectorGraphWord bought
    let original := encodeSteinerUnaryCutRowStream graph
    HubCoverageRun (steinerUnaryLateHubCoverageStart archive selected queue)
      (hubCoverageCfg (some (.reach HubCoverageReach.main)) {archive,bought := selected,original,raw,queue})
      (steinerUnarySccQuotientFrameClock.eval (archive.length+selected.length)) := by
  intro archive selected raw original
  let first := steinerUnarySccQuotientFrameStart archive selected
  let last := steinerUnarySccQuotientFrameHalted archive selected raw original
  let resume := HubCoverageLabel.reach HubCoverageReach.main
  let extra := hubCoverageTapes {queue}
  let mount := StackIndexEmbedding.mountedReturn hubCoverageFrameSlots hubCoverageFrameTag resume extra
  have child := StackIndexEmbedding.mountedReturn_run hubCoverageFrameSlots hubCoverageFrameTag resume extra
    (base := HubCoverageFrame.m) (host := hubCoverageProgram) (fun _ => rfl) (steinerUnarySccQuotientFrameMachine_run graph bought)
  have entered : mount first=steinerUnaryLateHubCoverageStart archive selected queue := by
    apply congrArg (fun t : HubCoverageTapes => (⟨some HubCoverageHost.main,hubCoverageInitial,t⟩ : HubCoverageHost.Cfg))
    apply hubCoverageFrameTapes {archive,bought := selected,queue} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=hubCoverageCfg (some resume) {archive,bought := selected,original,raw,queue} := by
    apply congrArg (fun t : HubCoverageTapes => (⟨some resume,hubCoverageInitial,t⟩ : HubCoverageHost.Cfg))
    apply hubCoverageFrameTapes {archive,bought := selected,original,raw,queue} last.stk
    intro i
    fin_cases i <;> rfl
  change HubCoverageRun (mount first) (mount last) (steinerUnarySccQuotientFrameClock.eval ((steinerUnarySccConnectorGraphWord graph).length+selected.length)) at child
  rw [entered,returned] at child
  simpa only [archive,List.length_reverse] using child

private noncomputable def hubCoverageReachRun {n : ℕ} (bought queries : List (HubCoverageArc n))
    (archive original suffix : HubCoverageWord) :
    let selected := encodeSteinerUnaryCutRowStream bought
    let raw := steinerUnarySccConnectorGraphWord bought
    let queue := encodeSteinerUnaryGraphReachBatch queries suffix
    let answer := steinerUnaryGraphReachBatchAnswer bought queries
    HubCoverageRun (hubCoverageCfg (some (.reach HubCoverageReach.main)) {archive,bought := selected,original,raw,queue})
      (hubCoverageCfg (some .finish) {archive,bought := selected,original,raw,answer,queue := suffix})
      (steinerUnaryGraphReachBatchClock.eval (raw.length+(encodeSteinerUnaryCutRowStream queries).length)) := by
  intro selected raw queue answer
  let first := steinerUnaryGraphReachBatchStart queue raw
  let last := steinerUnaryGraphReachBatchHalted suffix raw answer
  let extra := hubCoverageTapes {archive,bought := selected,original}
  let mount := StackIndexEmbedding.mountedReturn hubCoverageReachSlots hubCoverageReachTag .finish extra
  have child := StackIndexEmbedding.mountedReturn_run hubCoverageReachSlots hubCoverageReachTag .finish extra
    (base := HubCoverageReach.m) (host := hubCoverageProgram) (fun _ => rfl) (steinerUnaryGraphReachBatchMachine_run bought queries suffix)
  have entered : mount first=hubCoverageCfg (some (.reach HubCoverageReach.main)) {archive,bought := selected,original,raw,queue} := by
    apply congrArg (fun t : HubCoverageTapes => (⟨some (.reach HubCoverageReach.main),hubCoverageInitial,t⟩ : HubCoverageHost.Cfg))
    apply hubCoverageReachTapes {archive,bought := selected,original,raw,queue} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=hubCoverageCfg (some .finish) {archive,bought := selected,original,raw,answer,queue := suffix} := by
    apply congrArg (fun t : HubCoverageTapes => (⟨some .finish,hubCoverageInitial,t⟩ : HubCoverageHost.Cfg))
    apply hubCoverageReachTapes {archive,bought := selected,original,raw,answer,queue := suffix} last.stk
    intro i
    fin_cases i <;> rfl
  change HubCoverageRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem hubCoverageClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- The claimed set and query stream have a polynomial transition bound in their supplied sizes. -/
noncomputable def steinerUnaryLateHubCoverageClock : Polynomial ℕ :=
  steinerUnarySccQuotientFrameClock+steinerUnaryGraphReachBatchClock+Polynomial.C 1

/-- Read the existing purchases and test the original directed queries exactly against them. -/
noncomputable def steinerUnaryLateHubCoverageMachine_run {n : ℕ} (graph bought queries : List (HubCoverageArc n))
    (suffix : HubCoverageWord) :
    let archive := (steinerUnarySccConnectorGraphWord graph).reverse
    let selected := encodeSteinerUnaryCutRowStream bought
    let raw := steinerUnarySccConnectorGraphWord bought
    let original := encodeSteinerUnaryCutRowStream graph
    let queue := encodeSteinerUnaryGraphReachBatch queries suffix
    let answer := steinerUnaryGraphReachBatchAnswer bought queries
    let size := archive.length+selected.length+(encodeSteinerUnaryCutRowStream queries).length
    HubCoverageRun (steinerUnaryLateHubCoverageStart archive selected queue)
      (steinerUnaryLateHubCoverageHalted archive selected original raw answer suffix)
      (steinerUnaryLateHubCoverageClock.eval size) := by
  intro archive selected raw original queue answer size
  have frame := hubCoverageFrameRun graph bought queue
  have reach := hubCoverageReachRun bought queries archive original suffix
  have stop : HubCoverageRun (hubCoverageCfg (some .finish) {archive,bought := selected,original,raw,answer,queue := suffix})
      (steinerUnaryLateHubCoverageHalted archive selected original raw answer suffix) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := hubCoverageThen (hubCoverageThen frame reach) stop
  have frameFits : archive.length+selected.length≤size := Nat.le_add_right _ _
  have rawFits : raw.length≤archive.length+selected.length := by
    have originalSize : archive.length=n+1+original.length := by
      rw [show archive.length=(steinerUnarySccConnectorGraphWord graph).length from List.length_reverse]
      exact steinerUnarySccConnectorGraphWord_length graph
    have selectedSize : raw.length=n+1+selected.length := steinerUnarySccConnectorGraphWord_length bought
    omega
  have reachFits : raw.length+(encodeSteinerUnaryCutRowStream queries).length≤size := Nat.add_le_add_right rawFits _
  have ft : steinerUnarySccQuotientFrameClock.eval (archive.length+selected.length)≤steinerUnarySccQuotientFrameClock.eval size := hubCoverageClockMono _ frameFits
  have rt : steinerUnaryGraphReachBatchClock.eval (raw.length+(encodeSteinerUnaryCutRowStream queries).length)≤
      steinerUnaryGraphReachBatchClock.eval size := hubCoverageClockMono _ reachFits
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change steinerUnarySccQuotientFrameClock.eval (archive.length+selected.length)+
    steinerUnaryGraphReachBatchClock.eval (raw.length+(encodeSteinerUnaryCutRowStream queries).length)+1≤_
  simp only [steinerUnaryLateHubCoverageClock,Polynomial.eval_add,Polynomial.eval_C]
  omega

end OnlineReachabilityPreservers
