import OnlineReachabilityPreservers.SteinerUnaryLateHubPriorMachine

/-! Add hub-leg requests only when the preceding purchases do not serve the arrival. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HubAdmissionArc (n : ℕ) := Fin n × Fin n
private abbrev HubAdmissionSymbol := SteinerGraphSeedStartSymbol
private abbrev HubAdmissionWord := List HubAdmissionSymbol
private abbrev HubAdmissionLegs := steinerUnaryLateHubLegsMachine

/-- A previously served request adds no hub legs. -/
def steinerUnaryLateHubAdmittedRows {n : ℕ} (demand : HubAdmissionArc n) (route : Option (SteinerLateIntervalRoute n))
    (served : Bool) : List (HubAdmissionArc n) × List (HubAdmissionArc n) :=
  if served then ([],[]) else steinerUnaryLateHubLegRows demand route

/-- The two new rows extend exactly the two hub-leg projections of the late phase. -/
theorem steinerUnaryLateHubAdmittedRows_phase {n : ℕ} {G : Arcs (Fin n)} (early : EarlySteinerRule G) (limit : ℕ)
    (hubs : Finset (Fin n)) (history : SteinerPhaseTraces (Fin n)) (demand : HubAdmissionArc n)
    (afterEarly : limit≤history.early.length) :
    let next := steinerPhaseStep early limit hubs history demand
    let prior := hitRequests G hubs history.hits
    let route := steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval G demand).card (hitHub G hubs demand)
    let covered := decide (demand.1 ∈ reaches (hubPreserver G hubs history.hits) demand.2)
    let new := steinerUnaryLateHubAdmittedRows demand (some route) covered
    (hitRequests G hubs next.hits).map Prod.fst=prior.map Prod.fst++new.1 ∧
      (hitRequests G hubs next.hits).map Prod.snd=prior.map Prod.snd++new.2 := by
  intro next prior route covered new
  have exactLegs := steinerUnaryLateHubLegRows_hit G hubs demand (steinerThinThreshold n)
  by_cases diagonal : demand.1=demand.2
  · have reach : demand.1∈reaches (hubPreserver G hubs history.hits) demand.2 := by
      rw [diagonal]
      exact mem_reaches.mpr (Relation.ReflTransGen.refl)
    have yes : covered=true := decide_eq_true reach
    have noLegs : new=([],[]) := by
      change steinerUnaryLateHubAdmittedRows demand (some route) covered=_
      rw [yes]
      rfl
    simp [next,prior,steinerPhaseStep,diagonal,noLegs]
  · have phase : next=(match hitHub G hubs demand with
        | some _ => if demand.1∈reaches (hubPreserver G hubs history.hits) demand.2 then history
                    else {history with hits := history.hits++[demand]}
        | none => if demand∈history.thin then history else {history with thin := history.thin++[demand]}) := by
      simp only [next,steinerPhaseStep,ite_eq_right diagonal,ite_eq_right (Nat.not_lt.mpr afterEarly)]
      cases hitHub G hubs demand <;> rfl
    cases hit : hitHub G hubs demand with
    | none =>
      have empty : steinerUnaryLateHubLegRows demand (some route)=([],[]) := by
        change steinerUnaryLateHubLegRows demand (some route)=_ at exactLegs
        simpa only [hitRequests,List.filterMap_cons,List.filterMap_nil,hit,Option.map_none,List.map_nil] using exactLegs
      have same : next.hits=history.hits := by
        simp only [phase,hit]
        split <;> rfl
      rw [same]
      simp [prior,new,steinerUnaryLateHubAdmittedRows,empty]
    | some vertex =>
      by_cases reach : demand.1∈reaches (hubPreserver G hubs history.hits) demand.2
      · simp [phase,prior,new,covered,steinerUnaryLateHubAdmittedRows,hit,reach]
      · have ext : hitRequests G hubs (history.hits++[demand])=prior++hitRequests G hubs [demand] := by
          simp only [prior,hitRequests,List.filterMap_append]
        have shape : next.hits=history.hits++[demand] := by simp [phase,hit,reach]
        rw [shape,ext,List.map_append,List.map_append]
        change steinerUnaryLateHubLegRows demand (some route)=_ at exactLegs
        simp [new,covered,reach,steinerUnaryLateHubAdmittedRows,exactLegs]

private instance : DecidableEq HubAdmissionSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype HubAdmissionSymbol := HubAdmissionLegs.Γk₀Fin
private instance : Fintype HubAdmissionLegs.Λ := HubAdmissionLegs.ΛFin
private instance : Fintype HubAdmissionLegs.σ := HubAdmissionLegs.σFin

private inductive HubAdmissionLabel where
  | check | legs (state : HubAdmissionLegs.Λ) | finish
  deriving Fintype

private abbrev HubAdmissionRegister := Option HubAdmissionSymbol × HubAdmissionLegs.σ
private abbrev HubAdmissionCode := StackMachineTag.Program (Fin 8) HubAdmissionSymbol HubAdmissionLabel HubAdmissionRegister
private def hubAdmissionInitial : HubAdmissionRegister := (none,HubAdmissionLegs.initialState)
private def hubAdmissionSlots : Fin 7 ↪ Fin 8 := Fin.castAddEmb 1
private def hubAdmissionTag : StackMachineTag HubAdmissionSymbol HubAdmissionSymbol
    HubAdmissionLegs.Λ HubAdmissionLabel HubAdmissionLegs.σ HubAdmissionRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,state)
  readRegister := Prod.snd
  writeLabel := .legs
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hubAdmissionProgram : HubAdmissionLabel → HubAdmissionCode
  | .check => peek 7 (fun _ symbol => (symbol,HubAdmissionLegs.initialState)) <|
      branch (fun register => decide (register.1=some (steinerGraphSeedWordSymbol (some false))))
        (load (fun _ => hubAdmissionInitial) (goto fun _ => .legs HubAdmissionLegs.main)) (load (fun _ => hubAdmissionInitial) halt)
  | .legs state => StackIndexEmbedding.statement hubAdmissionSlots <|
      hubAdmissionTag.returningStatement .finish (HubAdmissionLegs.m state)
  | .finish => halt

/-- Check the previously computed coverage bit before reading a live hub reply. -/
abbrev steinerUnaryLateHubAdmissionMachine : FinTM2 where
  K := Fin 8
  k₀ := 0
  k₁ := 2
  Γ _ := HubAdmissionSymbol
  Λ := HubAdmissionLabel
  σ := HubAdmissionRegister
  main := .check
  initialState := hubAdmissionInitial
  m := hubAdmissionProgram

private abbrev HubAdmissionHost := steinerUnaryLateHubAdmissionMachine
private abbrev HubAdmissionTapes := Fin 8 → HubAdmissionWord
private def hubAdmissionTapes (route archive left right flag : HubAdmissionWord) : HubAdmissionTapes :=
  ![route,archive,left,right,[],[],[],flag]
private def hubAdmissionCfg (label : Option HubAdmissionLabel) (tapes : HubAdmissionTapes) : HubAdmissionHost.Cfg :=
  ⟨label,hubAdmissionInitial,tapes⟩
private abbrev HubAdmissionRun (first last : HubAdmissionHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime HubAdmissionHost.step first (some last) ticks

/-- Preserve the original router reply, archived demand and coverage bit. -/
def steinerUnaryLateHubAdmissionStart (route archive flag : HubAdmissionWord) : HubAdmissionHost.Cfg :=
  hubAdmissionCfg (some .check) (hubAdmissionTapes route archive [] [] flag)

/-- Return only the newly admitted hub legs in their original directions. -/
def steinerUnaryLateHubAdmissionHalted (route archive left right flag : HubAdmissionWord) : HubAdmissionHost.Cfg :=
  hubAdmissionCfg none (hubAdmissionTapes route archive left right flag)

/-- The reply, archived demand and flag are wired without further framing. -/
theorem steinerUnaryLateHubAdmissionStart_stk (route archive flag : HubAdmissionWord) :
    (steinerUnaryLateHubAdmissionStart route archive flag).stk=
      (![route,archive,[],[],[],[],[],flag] : Fin 8 → HubAdmissionWord) := rfl

/-- The two leg outputs leave all three inputs intact. -/
theorem steinerUnaryLateHubAdmissionHalted_stk (route archive left right flag : HubAdmissionWord) :
    (steinerUnaryLateHubAdmissionHalted route archive left right flag).stk=
      (![route,archive,left,right,[],[],[],flag] : Fin 8 → HubAdmissionWord) := rfl

private def hubAdmissionThen {first middle last : HubAdmissionHost.Cfg} {x y : ℕ}
    (before : HubAdmissionRun first middle x) (after : HubAdmissionRun middle last y) :
    HubAdmissionRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem hubAdmissionMountedTapes (reply archive left right flag : HubAdmissionWord)
    (child : Fin 7 → HubAdmissionWord)
    (used : ∀ i, child i=hubAdmissionTapes reply archive left right flag (hubAdmissionSlots i)) :
    StackIndexEmbedding.tapesAt hubAdmissionSlots (fun i => (child i).map id) (hubAdmissionTapes [] [] [] [] flag)=
      hubAdmissionTapes reply archive left right flag := by
  apply StackIndexEmbedding.tapesAt_map_id _ _ _ _ used
  intro p outside
  by_cases low : p.val<7
  · exact (outside ⟨p.val,low⟩ (Fin.ext rfl)).elim
  · have width := p.isLt
    have same : p=7 := Fin.ext (by omega)
    subst p
    rfl

private noncomputable def hubAdmissionRunLegs {n : ℕ} (demand : HubAdmissionArc n)
    (route : Option (SteinerLateIntervalRoute n)) (flag : HubAdmissionWord) :
    let reply := (route.map (fun mode => steinerUnaryLateIntervalRouteReply mode [])).getD []
    let archive := (steinerUnaryOriginalLateDemand demand).reverse
    let legs := steinerUnaryLateHubLegRows demand route
    let left := encodeSteinerUnaryCutRowStream legs.1
    let right := encodeSteinerUnaryCutRowStream legs.2
    HubAdmissionRun (hubAdmissionCfg (some (.legs HubAdmissionLegs.main)) (hubAdmissionTapes reply archive [] [] flag))
      (hubAdmissionCfg (some .finish) (hubAdmissionTapes reply archive left right flag))
      (steinerUnaryLateHubLegsClock.eval (reply.length+archive.length)) := by
  intro reply archive legs left right
  let first := steinerUnaryLateHubLegsStart reply archive
  let last := steinerUnaryLateHubLegsHalted reply archive left right
  let extra := hubAdmissionTapes [] [] [] [] flag
  let mount := StackIndexEmbedding.mountedReturn hubAdmissionSlots hubAdmissionTag .finish extra
  have child := StackIndexEmbedding.mountedReturn_run hubAdmissionSlots hubAdmissionTag .finish extra
    (base := HubAdmissionLegs.m) (host := hubAdmissionProgram) (fun _ => rfl) (steinerUnaryLateHubLegsMachine_run demand route)
  have entered : mount first=hubAdmissionCfg (some (.legs HubAdmissionLegs.main)) (hubAdmissionTapes reply archive [] [] flag) := by
    apply congrArg (fun t : HubAdmissionTapes => (⟨some (.legs HubAdmissionLegs.main),hubAdmissionInitial,t⟩ : HubAdmissionHost.Cfg))
    apply hubAdmissionMountedTapes reply archive [] [] flag first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=hubAdmissionCfg (some .finish) (hubAdmissionTapes reply archive left right flag) := by
    apply congrArg (fun t : HubAdmissionTapes => (⟨some .finish,hubAdmissionInitial,t⟩ : HubAdmissionHost.Cfg))
    apply hubAdmissionMountedTapes reply archive left right flag last.stk
    intro i
    fin_cases i <;> rfl
  change HubAdmissionRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

/-- The coverage check adds at most two transitions to the native hub-leg output. -/
noncomputable def steinerUnaryLateHubAdmissionClock : Polynomial ℕ := steinerUnaryLateHubLegsClock+Polynomial.C 2

/-- Produce the two new native request lists with the exact previously computed coverage bit. -/
noncomputable def steinerUnaryLateHubAdmissionMachine_run {n : ℕ} (demand : HubAdmissionArc n)
    (route : Option (SteinerLateIntervalRoute n)) (served : Bool) :
    let reply := (route.map (fun mode => steinerUnaryLateIntervalRouteReply mode [])).getD []
    let archive := (steinerUnaryOriginalLateDemand demand).reverse
    let legs := steinerUnaryLateHubAdmittedRows demand route served
    let flag := encodeSteinerUnaryGraphReachFlag served
    HubAdmissionRun (steinerUnaryLateHubAdmissionStart reply archive flag)
      (steinerUnaryLateHubAdmissionHalted reply archive (encodeSteinerUnaryCutRowStream legs.1) (encodeSteinerUnaryCutRowStream legs.2) flag)
      (steinerUnaryLateHubAdmissionClock.eval (reply.length+archive.length)) := by
  intro reply archive legs flag
  simp only [steinerUnaryLateHubAdmissionClock,Polynomial.eval_add,Polynomial.eval_C]
  cases served with
  | true =>
    have stop : HubAdmissionRun (steinerUnaryLateHubAdmissionStart reply archive flag)
        (steinerUnaryLateHubAdmissionHalted reply archive [] [] flag) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
    exact ⟨stop.toEvalsTo,stop.steps_le_m.trans (by omega)⟩
  | false =>
    have check : HubAdmissionRun (steinerUnaryLateHubAdmissionStart reply archive flag)
        (hubAdmissionCfg (some (.legs HubAdmissionLegs.main)) (hubAdmissionTapes reply archive [] [] flag)) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
    have run := hubAdmissionRunLegs demand route flag
    let left := encodeSteinerUnaryCutRowStream legs.1
    let right := encodeSteinerUnaryCutRowStream legs.2
    have halt : HubAdmissionRun (hubAdmissionCfg (some .finish) (hubAdmissionTapes reply archive left right flag))
        (steinerUnaryLateHubAdmissionHalted reply archive left right flag) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
    have all := hubAdmissionThen (hubAdmissionThen check run) halt
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by
      change 1+steinerUnaryLateHubLegsClock.eval (reply.length+archive.length)+1≤_
      omega)⟩

end OnlineReachabilityPreservers
