import OnlineReachabilityPreservers.SteinerUnaryForestOriginalLastDemandMachine

/-! Round and test service from the same original encoded prefix. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalRoundServiceSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalRoundServiceDemand := steinerUnaryForestOriginalLastDemandMachine
private abbrev OriginalRoundServiceWorker (h : ℕ) := steinerUnaryForestOriginalCanonicalRoundMachine h
private abbrev OriginalRoundServiceCheck := steinerUnaryForestCanonicalRoundServiceMachine
private abbrev OriginalRoundServiceWorkerLabel := (OriginalRoundServiceWorker 0).Λ
private abbrev OriginalRoundServiceWorkerRegister := (OriginalRoundServiceWorker 0).σ

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalRoundServiceSymbol := OriginalRoundServiceCheck.Γk₀Fin
private instance : Fintype OriginalRoundServiceDemand.Λ := OriginalRoundServiceDemand.ΛFin
private instance : Fintype OriginalRoundServiceDemand.σ := OriginalRoundServiceDemand.σFin
private instance : Fintype OriginalRoundServiceWorkerLabel := (OriginalRoundServiceWorker 0).ΛFin
private instance : Fintype OriginalRoundServiceWorkerRegister := (OriginalRoundServiceWorker 0).σFin
private instance : Fintype OriginalRoundServiceCheck.Λ := OriginalRoundServiceCheck.ΛFin
private instance : Fintype OriginalRoundServiceCheck.σ := OriginalRoundServiceCheck.σFin

private def originalRoundServiceBoundary : OriginalRoundServiceSymbol := Sum.inl ()
private def originalRoundServiceFinished : OriginalRoundServiceSymbol := Sum.inr (Sum.inr (Sum.inl (some .finished)))
private def originalRoundServiceKeyWire (token : SteinerUnaryCappedRowsSymbol) : OriginalRoundServiceSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr token)))

private def originalRoundServiceKeys {n : ℕ} (demand : Fin n × Fin n) : List OriginalRoundServiceSymbol :=
  (encodeSteinerUnaryRoundPriorVector [demand.2.val,demand.1.val]).map originalRoundServiceKeyWire

private inductive ForestOriginalRoundServiceLabel where
  | detect | save | prepend | restore | finish
  | demand (label : OriginalRoundServiceDemand.Λ)
  | round (label : OriginalRoundServiceWorkerLabel)
  | serve (label : OriginalRoundServiceCheck.Λ)
  deriving Fintype

private abbrev OriginalRoundServiceRegister :=
  Option OriginalRoundServiceSymbol × OriginalRoundServiceDemand.σ ×
    OriginalRoundServiceWorkerRegister × OriginalRoundServiceCheck.σ

private abbrev OriginalRoundServiceCode :=
  StackMachineTag.Program (Fin 102) OriginalRoundServiceSymbol ForestOriginalRoundServiceLabel OriginalRoundServiceRegister

private def originalRoundServiceRegister (seen : Option OriginalRoundServiceSymbol) : OriginalRoundServiceRegister :=
  (seen,OriginalRoundServiceDemand.initialState,(OriginalRoundServiceWorker 0).initialState,OriginalRoundServiceCheck.initialState)
private def originalRoundServiceInitial := originalRoundServiceRegister none

private def originalRoundServiceDemandEntry : ForestOriginalRoundServiceLabel := .demand OriginalRoundServiceDemand.main
private def originalRoundServiceRoundEntry : ForestOriginalRoundServiceLabel := .round (OriginalRoundServiceWorker 0).main
private def originalRoundServiceCheckEntry : ForestOriginalRoundServiceLabel := .serve OriginalRoundServiceCheck.main
private def originalRoundServiceDemandSlots : Fin 3 ↪ Fin 102 := Fin.castLEEmb (by decide)
private def originalRoundServiceWorkerSlots : Fin 101 ↪ Fin 102 := Fin.castLEEmb (by decide)
private def originalRoundServiceCheckSlots : Fin 35 ↪ Fin 102 := Fin.castLEEmb (by decide)

private def originalRoundServiceDemandTag : StackMachineTag OriginalRoundServiceSymbol OriginalRoundServiceSymbol
    OriginalRoundServiceDemand.Λ ForestOriginalRoundServiceLabel OriginalRoundServiceDemand.σ
    OriginalRoundServiceRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,(OriginalRoundServiceWorker 0).initialState,OriginalRoundServiceCheck.initialState)
  readRegister r := r.2.1
  writeLabel := .demand
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalRoundServiceWorkerTag : StackMachineTag OriginalRoundServiceSymbol OriginalRoundServiceSymbol
    OriginalRoundServiceWorkerLabel ForestOriginalRoundServiceLabel OriginalRoundServiceWorkerRegister
    OriginalRoundServiceRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,OriginalRoundServiceDemand.initialState,r,OriginalRoundServiceCheck.initialState)
  readRegister r := r.2.2.1
  writeLabel := .round
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalRoundServiceCheckTag : StackMachineTag OriginalRoundServiceSymbol OriginalRoundServiceSymbol
    OriginalRoundServiceCheck.Λ ForestOriginalRoundServiceLabel OriginalRoundServiceCheck.σ
    OriginalRoundServiceRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,OriginalRoundServiceDemand.initialState,(OriginalRoundServiceWorker 0).initialState,r)
  readRegister r := r.2.2.2
  writeLabel := .serve
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalRoundServiceMove (source destination : Fin 102) (apart : source ≠ destination)
    (delimiter : Option OriginalRoundServiceSymbol) (again after : ForestOriginalRoundServiceLabel) :
    StackPrefixMove (Fin 102) OriginalRoundServiceSymbol ForestOriginalRoundServiceLabel OriginalRoundServiceRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := again
  after := some after
  initial := originalRoundServiceInitial
  record := originalRoundServiceRegister
  read := Prod.fst
  read_record _ := rfl

private def originalRoundServiceSave :=
  originalRoundServiceMove 0 101 (by decide) (some originalRoundServiceBoundary) .save originalRoundServiceRoundEntry
private def originalRoundServiceRestore :=
  originalRoundServiceMove 101 0 (by decide) none .restore originalRoundServiceCheckEntry

private def originalRoundServiceNext (label : ForestOriginalRoundServiceLabel) : OriginalRoundServiceCode :=
  load (fun _ => originalRoundServiceInitial) (goto fun _ => label)
private def originalRoundServiceStop : OriginalRoundServiceCode := load (fun _ => originalRoundServiceInitial) halt

private def originalRoundServiceProgram (h : ℕ) : ForestOriginalRoundServiceLabel → OriginalRoundServiceCode
  | .demand label => StackIndexEmbedding.statement originalRoundServiceDemandSlots
      (originalRoundServiceDemandTag.returningStatement .detect (OriginalRoundServiceDemand.m label))
  | .detect => peek 0 (fun _ => originalRoundServiceRegister) <|
      branch (fun r => decide (r.1 = some originalRoundServiceBoundary))
        originalRoundServiceStop (originalRoundServiceNext .save)
  | .save => originalRoundServiceSave.code
  | .round label => StackIndexEmbedding.statement originalRoundServiceWorkerSlots
      (originalRoundServiceWorkerTag.returningStatement .prepend ((OriginalRoundServiceWorker h).m label))
  | .prepend => push 0 (fun _ => originalRoundServiceBoundary) (originalRoundServiceNext .restore)
  | .restore => originalRoundServiceRestore.code
  | .serve label => StackIndexEmbedding.statement originalRoundServiceCheckSlots
      (originalRoundServiceCheckTag.returningStatement .finish (OriginalRoundServiceCheck.m label))
  | .finish => halt

/-- The native round reads the actual last demand and checks its service after rounding. -/
abbrev steinerUnaryForestOriginalRoundServiceMachine (h : ℕ) : FinTM2 where
  K := Fin 102
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalRoundServiceSymbol
  Λ := ForestOriginalRoundServiceLabel
  σ := OriginalRoundServiceRegister
  m := originalRoundServiceProgram h
  main := originalRoundServiceDemandEntry
  initialState := originalRoundServiceInitial

private abbrev OriginalRoundServiceHost := steinerUnaryForestOriginalRoundServiceMachine

private noncomputable def originalRoundServiceFrameBound (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalLastDemandSize+steinerUnaryForestOriginalCanonicalRoundSize h+Polynomial.C 1

/-- Demand extraction, rounding, and service have a polynomial clock in the original context length. -/
noncomputable def steinerUnaryForestOriginalRoundServiceClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalLastDemandClock+steinerUnaryForestOriginalCanonicalRoundClock h+
    steinerUnaryForestCanonicalRoundServiceClock.comp (originalRoundServiceFrameBound h)+
    Polynomial.C 2*steinerUnaryForestOriginalLastDemandSize+Polynomial.C 5

private def originalRoundServiceTapes (live held : List OriginalRoundServiceSymbol) :
    Fin 102 → List OriginalRoundServiceSymbol :=
  Function.update (Function.update (fun _ => []) 101 held) 0 live

private def originalRoundServiceCfg (h : ℕ) (label : Option ForestOriginalRoundServiceLabel)
    (live held : List OriginalRoundServiceSymbol) : (OriginalRoundServiceHost h).Cfg :=
  ⟨label,originalRoundServiceInitial,originalRoundServiceTapes live held⟩

private abbrev OriginalRoundServiceRun {h : ℕ} (a b : (OriginalRoundServiceHost h).Cfg) (time : ℕ) :=
  EvalsToInTime (OriginalRoundServiceHost h).step a (some b) time

private def originalRoundServiceThen {h : ℕ} {a b c : (OriginalRoundServiceHost h).Cfg} {x y : ℕ}
    (first : OriginalRoundServiceRun (h := h) a b x) (second : OriginalRoundServiceRun (h := h) b c y) :
    OriginalRoundServiceRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def originalRoundServiceTick {h : ℕ} {a b : (OriginalRoundServiceHost h).Cfg}
    (one : (OriginalRoundServiceHost h).step a = some b) : OriginalRoundServiceRun (h := h) a b 1 :=
  ⟨⟨1,one⟩,le_rfl⟩

private theorem originalRoundServiceReadLive (live held : List OriginalRoundServiceSymbol) :
    originalRoundServiceTapes live held 0 = live := Function.update_self ..

private theorem originalRoundServiceSetLive (live held next : List OriginalRoundServiceSymbol) :
    Function.update (originalRoundServiceTapes live held) 0 next = originalRoundServiceTapes next held :=
  Function.update_idem ..

private theorem originalRoundServiceSetHeld (live held next : List OriginalRoundServiceSymbol) :
    Function.update (originalRoundServiceTapes live held) 101 next = originalRoundServiceTapes live next := by
  unfold originalRoundServiceTapes
  rw [Function.update_comm (by decide : (0 : Fin 102) ≠ 101),Function.update_idem]

private theorem originalRoundServiceSingleton (h : ℕ) (label : Option ForestOriginalRoundServiceLabel)
    (word : List OriginalRoundServiceSymbol) :
    originalRoundServiceCfg h label word [] = ⟨label,originalRoundServiceInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label originalRoundServiceInitial)
  rw [originalRoundServiceTapes,Function.update_eq_self]
  exact funext fun slot => Function.update_apply (fun _ : Fin 102 => []) 0 word slot

private noncomputable def originalRoundServiceDemandRun (h : ℕ) {n : ℕ}
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    let output := steinerForestOriginalLastDemandAnswer h graph arrivals tape
    OriginalRoundServiceRun (h := h) (originalRoundServiceCfg h (some originalRoundServiceDemandEntry) context [])
      (originalRoundServiceCfg h (some .detect) output []) (steinerUnaryForestOriginalLastDemandClock.eval context.length) := by
  intro context output
  let extra : Fin 102 → List OriginalRoundServiceSymbol := fun _ => []
  have vacant (slot : Fin 3) : extra (originalRoundServiceDemandSlots slot) = [] := rfl
  have begin := StackIndexEmbedding.mountedReturn_singleton originalRoundServiceDemandSlots originalRoundServiceDemandTag .detect
    extra vacant rfl (initList OriginalRoundServiceDemand context) 0 context originalRoundServiceDemandEntry originalRoundServiceInitial
    rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton originalRoundServiceDemandSlots originalRoundServiceDemandTag .detect
    extra vacant rfl (haltList OriginalRoundServiceDemand output) 0 output .detect originalRoundServiceInitial rfl rfl (fun _ => rfl)
  have native := steinerUnaryForestOriginalLastDemandMachine_run h graph arrivals tape
  have run := StackIndexEmbedding.mountedReturn_run originalRoundServiceDemandSlots originalRoundServiceDemandTag .detect extra
    (base := OriginalRoundServiceDemand.m) (host := originalRoundServiceProgram h) (fun _ => rfl) native
  rw [begin,finish] at run
  change EvalsToInTime (TM2.step (originalRoundServiceProgram h)) _ (some _) _
  simpa only [originalRoundServiceCfg,originalRoundServiceTapes,Function.update_eq_self,extra,context,
    show originalRoundServiceDemandSlots 0 = 0 from rfl] using run

private theorem originalRoundServiceKeyClean {n : ℕ} (demand : Fin n × Fin n) :
    ∀ token ∈ originalRoundServiceKeys demand, token ≠ originalRoundServiceBoundary := by
  intro token member someBoundary
  obtain ⟨atom,_,rfl⟩ := List.mem_map.mp member
  cases someBoundary

private theorem originalRoundServiceKeyPresent {n : ℕ} (demand : Fin n × Fin n) :
    originalRoundServiceKeys demand ≠ [] := by
  intro empty
  have measured := congrArg List.length empty
  simp only [originalRoundServiceKeys,List.length_map,encodeSteinerUnaryRoundPriorVector_length,List.length_nil,
    List.length_cons,List.sum_cons,List.sum_nil] at measured
  omega

private def originalRoundServiceSaveRun (h : ℕ) {n : ℕ} (demand : Fin n × Fin n) (context : List OriginalRoundServiceSymbol) :
    let keys := originalRoundServiceKeys demand
    OriginalRoundServiceRun (h := h) (originalRoundServiceCfg h (some .detect) (keys++originalRoundServiceBoundary::context) [])
      (originalRoundServiceCfg h (some originalRoundServiceRoundEntry) context keys.reverse) (keys.length+2) := by
  intro keys
  let raw := keys++originalRoundServiceBoundary::context
  have nonempty : keys ≠ [] := originalRoundServiceKeyPresent demand
  have clean (token : OriginalRoundServiceSymbol) (member : token ∈ keys) :
      token ≠ originalRoundServiceBoundary := originalRoundServiceKeyClean demand token member
  have present : raw.head? ≠ some originalRoundServiceBoundary := by
    cases shape : keys with
    | nil => exact (nonempty shape).elim
    | cons token rest =>
      have mem : token ∈ keys := by rw [shape]; exact List.mem_cons_self ..
      intro bad
      apply clean token mem
      simp only [raw,shape,List.cons_append,List.head?_cons,Option.some.injEq] at bad
      exact bad
  have detect : OriginalRoundServiceRun (h := h) (originalRoundServiceCfg h (some .detect) raw [])
      (originalRoundServiceCfg h (some .save) raw []) 1 := by
    apply originalRoundServiceTick
    change some (TM2.stepAux (originalRoundServiceProgram h .detect) originalRoundServiceInitial
      (originalRoundServiceTapes raw [])) = _
    have different : decide (raw.head? = some originalRoundServiceBoundary) = false := decide_eq_false present
    simp only [originalRoundServiceProgram,TM2.stepAux,originalRoundServiceReadLive,originalRoundServiceRegister,different,Bool.cond_false]
    rfl
  let part := originalRoundServiceSave
  let tapes := originalRoundServiceTapes raw []
  have allowed (token : OriginalRoundServiceSymbol) (member : token ∈ keys) : part.accept (some token) = true := by
    obtain ⟨atom,_,rfl⟩ := List.mem_map.mp member
    rfl
  have run := part.run (host := originalRoundServiceProgram h) rfl keys (originalRoundServiceBoundary::context) tapes rfl allowed rfl
  have saved : part.afterTapes keys (originalRoundServiceBoundary::context) tapes = originalRoundServiceTapes context keys.reverse := by
    change Function.update (Function.update tapes 101 ([]++keys.reverse++[])) 0 context = _
    simp only [tapes,List.nil_append,List.append_nil,originalRoundServiceSetLive,originalRoundServiceSetHeld]
  rw [saved] at run
  have second : OriginalRoundServiceRun (h := h) (originalRoundServiceCfg h (some .save) raw [])
      (originalRoundServiceCfg h (some originalRoundServiceRoundEntry) context keys.reverse) (keys.length+1) := run
  simpa only [show 1+(keys.length+1) = keys.length+2 by omega] using originalRoundServiceThen detect second

private noncomputable def originalRoundServiceWorkerRun (h : ℕ)
    {input output : List OriginalRoundServiceSymbol} {clock : ℕ}
    (native : TM2OutputsInTime (OriginalRoundServiceWorker h) input (some output) clock)
    (held : List OriginalRoundServiceSymbol) :
    OriginalRoundServiceRun (h := h) (originalRoundServiceCfg h (some originalRoundServiceRoundEntry) input held)
      (originalRoundServiceCfg h (some .prepend) output held) clock := by
  let extra := Function.update (fun _ : Fin 102 => []) 101 held
  have vacant (slot : Fin 101) : extra (originalRoundServiceWorkerSlots slot) = [] := by
    apply Function.update_of_ne
    intro eq
    have value : slot.val = 101 := congrArg Fin.val eq
    omega
  have begin := StackIndexEmbedding.mountedReturn_singleton originalRoundServiceWorkerSlots originalRoundServiceWorkerTag .prepend
    extra vacant rfl (initList (OriginalRoundServiceWorker h) input) 0 input originalRoundServiceRoundEntry originalRoundServiceInitial
    rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton originalRoundServiceWorkerSlots originalRoundServiceWorkerTag .prepend
    extra vacant rfl (haltList (OriginalRoundServiceWorker h) output) 0 output .prepend originalRoundServiceInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalRoundServiceWorkerSlots originalRoundServiceWorkerTag .prepend extra
    (base := (OriginalRoundServiceWorker h).m) (host := originalRoundServiceProgram h) (fun _ => rfl) native
  rw [begin,finish] at run
  exact run

private def originalRoundServiceFrameRun (h : ℕ) (keys reply : List OriginalRoundServiceSymbol) :
    OriginalRoundServiceRun (h := h) (originalRoundServiceCfg h (some .prepend) reply keys.reverse)
      (originalRoundServiceCfg h (some originalRoundServiceCheckEntry) (keys++originalRoundServiceBoundary::reply) []) (keys.length+2) := by
  let withDivider := originalRoundServiceBoundary::reply
  let tapes := originalRoundServiceTapes withDivider keys.reverse
  have tick : OriginalRoundServiceRun (h := h) (originalRoundServiceCfg h (some .prepend) reply keys.reverse)
      (originalRoundServiceCfg h (some .restore) withDivider keys.reverse) 1 := by
    apply originalRoundServiceTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some ForestOriginalRoundServiceLabel.restore) originalRoundServiceInitial)
    rw [originalRoundServiceReadLive,originalRoundServiceSetLive]
  let part := originalRoundServiceRestore
  have run := part.runAll (host := originalRoundServiceProgram h) rfl keys.reverse tapes rfl rfl
  have exactFrame : part.afterTapes keys.reverse [] tapes =
      originalRoundServiceTapes (keys++originalRoundServiceBoundary::reply) [] := by
    change Function.update (Function.update tapes 0 ([]++keys.reverse.reverse++withDivider)) 101 [] = _
    simp only [tapes,withDivider,List.nil_append,List.reverse_reverse,originalRoundServiceSetLive,originalRoundServiceSetHeld]
  rw [exactFrame,List.length_reverse] at run
  have restore : OriginalRoundServiceRun (h := h) (originalRoundServiceCfg h (some .restore) withDivider keys.reverse)
      (originalRoundServiceCfg h (some originalRoundServiceCheckEntry) (keys++originalRoundServiceBoundary::reply) []) (keys.length+1) := run
  simpa only [show 1+(keys.length+1) = keys.length+2 by omega] using originalRoundServiceThen tick restore

private noncomputable def originalRoundServiceCheckRun (h : ℕ)
    {input output : List OriginalRoundServiceSymbol} {clock : ℕ}
    (native : TM2OutputsInTime OriginalRoundServiceCheck input (some output) clock) :
    OriginalRoundServiceRun (h := h) (originalRoundServiceCfg h (some originalRoundServiceCheckEntry) input [])
      (originalRoundServiceCfg h none output []) (clock+1) := by
  let extra : Fin 102 → List OriginalRoundServiceSymbol := fun _ => []
  have vacant (slot : Fin 35) : extra (originalRoundServiceCheckSlots slot) = [] := rfl
  have begin := StackIndexEmbedding.mountedReturn_singleton originalRoundServiceCheckSlots originalRoundServiceCheckTag .finish
    extra vacant rfl (initList OriginalRoundServiceCheck input) 0 input originalRoundServiceCheckEntry originalRoundServiceInitial
    rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton originalRoundServiceCheckSlots originalRoundServiceCheckTag .finish
    extra vacant rfl (haltList OriginalRoundServiceCheck output) 0 output .finish originalRoundServiceInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalRoundServiceCheckSlots originalRoundServiceCheckTag .finish extra
    (base := OriginalRoundServiceCheck.m) (host := originalRoundServiceProgram h) (fun _ => rfl) native
  rw [begin,finish] at run
  have mounted : OriginalRoundServiceRun (h := h) (originalRoundServiceCfg h (some originalRoundServiceCheckEntry) input [])
      (originalRoundServiceCfg h (some .finish) output []) clock := by
    change EvalsToInTime (TM2.step (originalRoundServiceProgram h)) _ (some _) _
    simpa only [originalRoundServiceCfg,originalRoundServiceTapes,Function.update_eq_self,extra,
      show originalRoundServiceCheckSlots 0 = 0 from rfl] using run
  have halt : OriginalRoundServiceRun (h := h) (originalRoundServiceCfg h (some .finish) output [])
      (originalRoundServiceCfg h none output []) 1 := originalRoundServiceTick (h := h) rfl
  exact originalRoundServiceThen mounted halt

private theorem originalRoundServiceMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

set_option maxHeartbeats 1200000 in
private noncomputable def originalRoundServiceCompose (h : ℕ) {n : ℕ}
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (demand : Fin n × Fin n)
    (last : arrivals.getLast? = some demand) (reply output : List OriginalRoundServiceSymbol)
    (round : let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
      TM2OutputsInTime (OriginalRoundServiceWorker h) context (some reply)
        ((steinerUnaryForestOriginalCanonicalRoundClock h).eval context.length))
    (service : let frame := encodeSteinerForestCanonicalRoundService demand.1 demand.2 reply
      TM2OutputsInTime OriginalRoundServiceCheck frame (some output)
        (steinerUnaryForestCanonicalRoundServiceClock.eval frame.length)) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    TM2OutputsInTime (OriginalRoundServiceHost h) context (some output)
      ((steinerUnaryForestOriginalRoundServiceClock h).eval context.length) := by
  intro context
  let keys := originalRoundServiceKeys demand
  let frame := encodeSteinerForestCanonicalRoundService demand.1 demand.2 reply
  let framedContext := steinerForestOriginalLastDemandAnswer h graph arrivals tape
  have keysContext : framedContext = keys++originalRoundServiceBoundary::context :=
    steinerForestOriginalLastDemandAnswer_service h graph arrivals tape demand last
  have first := originalRoundServiceDemandRun h graph arrivals tape
  change OriginalRoundServiceRun (h := h) (originalRoundServiceCfg h (some originalRoundServiceDemandEntry) context [])
    (originalRoundServiceCfg h (some .detect) framedContext []) (steinerUnaryForestOriginalLastDemandClock.eval context.length) at first
  rw [keysContext] at first
  have save := originalRoundServiceSaveRun h demand context
  have rounded := originalRoundServiceWorkerRun h round keys.reverse
  have assemble := originalRoundServiceFrameRun h keys reply
  have checked := originalRoundServiceCheckRun h service
  have all := originalRoundServiceThen (originalRoundServiceThen (originalRoundServiceThen
    (originalRoundServiceThen first save) rounded) assemble) checked
  rw [originalRoundServiceSingleton,originalRoundServiceSingleton] at all
  have keyLength : keys.length ≤ steinerUnaryForestOriginalLastDemandSize.eval context.length := by
    have fits := steinerForestOriginalLastDemandAnswer_length_le h graph arrivals tape
    change framedContext.length ≤ steinerUnaryForestOriginalLastDemandSize.eval context.length at fits
    rw [keysContext,List.length_append,List.length_cons] at fits
    omega
  have replyLength : reply.length ≤ (steinerUnaryForestOriginalCanonicalRoundSize h).eval context.length := by
    simpa only [steinerUnaryForestOriginalCanonicalRoundSize,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
      using steinerFinTM2OutputLength_le (OriginalRoundServiceWorker h) round
  have frameLength : frame.length = keys.length+reply.length+1 := by
    change (keys++originalRoundServiceBoundary::reply).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have frameFits : frame.length ≤ (originalRoundServiceFrameBound h).eval context.length := by
    simp only [originalRoundServiceFrameBound,Polynomial.eval_add,Polynomial.eval_C,frameLength]
    omega
  have clock := originalRoundServiceMono steinerUnaryForestCanonicalRoundServiceClock frameFits
  change steinerUnaryForestCanonicalRoundServiceClock.eval frame.length ≤
    steinerUnaryForestCanonicalRoundServiceClock.eval ((originalRoundServiceFrameBound h).eval context.length) at clock
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change steinerUnaryForestOriginalLastDemandClock.eval context.length+(keys.length+2)+
    (steinerUnaryForestOriginalCanonicalRoundClock h).eval context.length+(keys.length+2)+
    (steinerUnaryForestCanonicalRoundServiceClock.eval frame.length+1) ≤
      (steinerUnaryForestOriginalRoundServiceClock h).eval context.length
  simp only [steinerUnaryForestOriginalRoundServiceClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_comp]
  omega

/-- A fully decoded nonempty original prefix gives the paper's expanded rounding graph and its service flag. -/
noncomputable def steinerUnaryForestOriginalRoundServiceMachine_run_decoded {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (demand : Fin n × Fin n)
    (last : arrivals.getLast? = some demand) (enough : steinerBitBudget graph.toFinset h ≤ tape.length) {decoded}
    (read : decodeCompleteSteinerSeed graph.toFinset h
      (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
      (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (tape.take (steinerBitBudget graph.toFinset h)) = some decoded) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    let rounded := expandHeightForest graph.toFinset (earlyMetricAt graph.toFinset h arrivals decoded.1.1)
    TM2OutputsInTime (OriginalRoundServiceHost h) context
      (some (steinerForestCanonicalRoundServiceAnswer rounded demand.1 demand.2))
      ((steinerUnaryForestOriginalRoundServiceClock h).eval context.length) :=
  originalRoundServiceCompose h graph arrivals tape demand last _ _
    (steinerUnaryForestOriginalCanonicalRoundMachine_run_decoded h graph arrivals tape enough read)
    (steinerUnaryForestCanonicalRoundServiceMachine_run_prefix graph.toFinset h arrivals decoded.1.1 demand.1 demand.2)

/-- Either exact short reply from the original round remains available after the native service stage. -/
noncomputable def steinerUnaryForestOriginalRoundServiceMachine_run_short {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (demand : Fin n × Fin n)
    (last : arrivals.getLast? = some demand)
    (short : (steinerForestOriginalCanonicalRoundAnswer h graph arrivals tape).head? ≠ some originalRoundServiceFinished) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    let reply := steinerForestOriginalCanonicalRoundAnswer h graph arrivals tape
    TM2OutputsInTime (OriginalRoundServiceHost h) context (some reply)
      ((steinerUnaryForestOriginalRoundServiceClock h).eval context.length) :=
  originalRoundServiceCompose h graph arrivals tape demand last _ _
    (steinerUnaryForestOriginalCanonicalRoundMachine_run h graph arrivals tape)
    (steinerUnaryForestCanonicalRoundServiceMachine_run_short demand.1 demand.2 _ short)

/-- With no arrivals the empty demand field stops the round before sampling or service. -/
noncomputable def steinerUnaryForestOriginalRoundServiceMachine_run_empty {n : ℕ} (h : ℕ)
    (graph : List (Fin n × Fin n)) (tape : List Bool) :
    let context := steinerForestOriginalScheduledRoundContext h graph [] tape
    TM2OutputsInTime (OriginalRoundServiceHost h) context (some (steinerForestOriginalLastDemandAnswer h graph [] tape))
      ((steinerUnaryForestOriginalRoundServiceClock h).eval context.length) := by
  intro context
  let answer := steinerForestOriginalLastDemandAnswer h graph [] tape
  have frame : answer = originalRoundServiceBoundary::context := rfl
  have first := originalRoundServiceDemandRun h graph [] tape
  change OriginalRoundServiceRun (h := h) (originalRoundServiceCfg h (some originalRoundServiceDemandEntry) context [])
    (originalRoundServiceCfg h (some .detect) answer []) (steinerUnaryForestOriginalLastDemandClock.eval context.length) at first
  have stop : OriginalRoundServiceRun (h := h)
      (originalRoundServiceCfg h (some .detect) answer []) (originalRoundServiceCfg h none answer []) 1 := by
    rw [frame]
    exact originalRoundServiceTick (h := h) rfl
  have all := originalRoundServiceThen first stop
  rw [originalRoundServiceSingleton,originalRoundServiceSingleton] at all
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change steinerUnaryForestOriginalLastDemandClock.eval context.length+1 ≤
    (steinerUnaryForestOriginalRoundServiceClock h).eval context.length
  simp only [steinerUnaryForestOriginalRoundServiceClock,Polynomial.eval_add,Polynomial.eval_C]
  omega

/-- Any completed original round reply gives the exact service decision on that graph. -/
noncomputable def steinerUnaryForestOriginalRoundServiceMachine_run_canonical {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (demand : Fin n × Fin n)
    (last : arrivals.getLast? = some demand) (rounded : Arcs (Fin n))
    (reply : steinerForestOriginalCanonicalRoundAnswer h graph arrivals tape = steinerForestCanonicalRoundGraphWord rounded) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    TM2OutputsInTime (OriginalRoundServiceHost h) context
      (some (steinerForestCanonicalRoundServiceAnswer rounded demand.1 demand.2))
      ((steinerUnaryForestOriginalRoundServiceClock h).eval context.length) := by
  intro context
  have run := steinerUnaryForestOriginalCanonicalRoundMachine_run h graph arrivals tape
  dsimp only at run
  rw [reply] at run
  exact originalRoundServiceCompose h graph arrivals tape demand last _ _ run
    (steinerUnaryForestCanonicalRoundServiceMachine_run_finished rounded demand.1 demand.2)

noncomputable def steinerUnaryForestOriginalRoundServiceSize (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (steinerFinTM2PushBound (OriginalRoundServiceHost h))*steinerUnaryForestOriginalRoundServiceClock h

/-- The output of any of the certified service branches has a polynomial size bound. -/
theorem steinerForestOriginalRoundServiceOutput_length_le (h : ℕ) {input output : List OriginalRoundServiceSymbol}
    (run : TM2OutputsInTime (OriginalRoundServiceHost h) input (some output)
      ((steinerUnaryForestOriginalRoundServiceClock h).eval input.length)) :
    output.length ≤ (steinerUnaryForestOriginalRoundServiceSize h).eval input.length := by
  simpa only [steinerUnaryForestOriginalRoundServiceSize,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
    using steinerFinTM2OutputLength_le (OriginalRoundServiceHost h) run

end OnlineReachabilityPreservers
