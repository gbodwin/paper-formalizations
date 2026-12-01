import OnlineReachabilityPreservers.SteinerUnaryLateThinCandidateMachine

/-! Pass the live original late routing result to the non-diagonal thin candidate filter. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalThinArc (n : ℕ) := Fin n × Fin n
private abbrev OriginalThinSymbol := SteinerGraphSeedStartSymbol
private abbrev OriginalThinWord := List OriginalThinSymbol
private abbrev OriginalThinDecision (h : ℕ) := steinerUnaryOriginalLateDecisionMachine h
private abbrev OriginalThinCandidate := steinerUnaryLateThinCandidateMachine
private abbrev OriginalThinPorts := Fin (57+9)
private abbrev OriginalThinTapes := OriginalThinPorts → OriginalThinWord
private abbrev OriginalThinLower := Fin 57 → OriginalThinWord
private abbrev OriginalThinUpper := Fin 9 → OriginalThinWord

private instance : Fintype OriginalThinSymbol := OriginalThinCandidate.Γk₀Fin
private instance : Fintype (OriginalThinDecision 0).Λ := (OriginalThinDecision 0).ΛFin
private instance : Fintype (OriginalThinDecision 0).σ := (OriginalThinDecision 0).σFin
private instance : Fintype OriginalThinCandidate.Λ := OriginalThinCandidate.ΛFin
private instance : Fintype OriginalThinCandidate.σ := OriginalThinCandidate.σFin

private inductive OriginalThinLabel where
  | decision (state : (OriginalThinDecision 0).Λ)
  | candidate (state : OriginalThinCandidate.Λ)
  | finish
  deriving Fintype

private abbrev OriginalThinRegister := (OriginalThinDecision 0).σ × OriginalThinCandidate.σ
private abbrev OriginalThinCode := StackMachineTag.Program OriginalThinPorts OriginalThinSymbol OriginalThinLabel OriginalThinRegister
private def originalThinInitial : OriginalThinRegister := ((OriginalThinDecision 0).initialState,OriginalThinCandidate.initialState)
private def originalThinLow : Fin 57 ↪ OriginalThinPorts := Fin.castAddEmb 9
private def originalThinHigh : Fin 9 ↪ OriginalThinPorts := Fin.natAddEmb 57
private def originalThinCandidatePortNumber (i : Fin 9) : ℕ := if i.val=5 then 48 else if i.val=6 then 50 else 57+i.val
private def originalThinCandidatePort (i : Fin 9) : OriginalThinPorts :=
  ⟨originalThinCandidatePortNumber i,by
    unfold originalThinCandidatePortNumber
    have room := i.isLt
    split <;> (try split) <;> omega⟩
private def originalThinCandidateSlots : Fin 9 ↪ OriginalThinPorts where
  toFun := originalThinCandidatePort
  inj' := by
    intro a b eq
    have same : originalThinCandidatePortNumber a=originalThinCandidatePortNumber b := congrArg Fin.val eq
    have rangeA := a.isLt
    have rangeB := b.isLt
    apply Fin.ext
    unfold originalThinCandidatePortNumber at same
    repeat (first | omega | split at same)

private def originalThinDecisionTag : StackMachineTag OriginalThinSymbol OriginalThinSymbol
    (OriginalThinDecision 0).Λ OriginalThinLabel (OriginalThinDecision 0).σ OriginalThinRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,OriginalThinCandidate.initialState)
  readRegister := Prod.fst
  writeLabel := .decision
  read_written_symbol _ := rfl
  read_written_register _ := rfl
private def originalThinCandidateTag : StackMachineTag OriginalThinSymbol OriginalThinSymbol
    OriginalThinCandidate.Λ OriginalThinLabel OriginalThinCandidate.σ OriginalThinRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := ((OriginalThinDecision 0).initialState,r)
  readRegister := Prod.snd
  writeLabel := .candidate
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalThinProgram (height : ℕ) : OriginalThinLabel → OriginalThinCode
  | .decision state => StackIndexEmbedding.statement originalThinLow <|
      originalThinDecisionTag.returningStatement (.candidate OriginalThinCandidate.main) ((OriginalThinDecision height).m state)
  | .candidate state => StackIndexEmbedding.statement originalThinCandidateSlots <|
      originalThinCandidateTag.returningStatement .finish (OriginalThinCandidate.m state)
  | .finish => halt

/-- Compute the exact thin candidate from a single original graph, finite seed, and request. -/
abbrev steinerUnaryOriginalLateThinCandidateMachine (height : ℕ) : FinTM2 where
  K := OriginalThinPorts
  k₀ := originalThinLow (OriginalThinDecision height).k₀
  k₁ := originalThinHigh 7
  Γ _ := OriginalThinSymbol
  Λ := OriginalThinLabel
  σ := OriginalThinRegister
  main := .decision (OriginalThinDecision height).main
  initialState := originalThinInitial
  m := originalThinProgram height

private abbrev OriginalThinHost := steinerUnaryOriginalLateThinCandidateMachine
private def originalThinMask (high : OriginalThinUpper) (i : Fin 9) : OriginalThinWord := if i=5 ∨ i=6 then [] else high i
private def originalThinTapes (decision : OriginalThinLower) (candidate : OriginalThinUpper) : OriginalThinTapes :=
  Fin.addCases decision (originalThinMask candidate)
private def originalThinCfg (h : ℕ) (label : Option OriginalThinLabel) (decision : OriginalThinLower) (candidate : OriginalThinUpper) :
    (OriginalThinHost h).Cfg := ⟨label,originalThinInitial,originalThinTapes decision candidate⟩
private abbrev OriginalThinRun {height : ℕ} (first last : (OriginalThinHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (OriginalThinHost height).step first (some last) ticks

/-- Only the original finite-seed request frame is present on entry. -/
def steinerUnaryOriginalLateThinCandidateStart (h : ℕ) (input : OriginalThinWord) : (OriginalThinHost h).Cfg :=
  ⟨some (OriginalThinHost h).main,originalThinInitial,fun i => if i=56 then input else []⟩

/-- Retain the live decision and its archives as well as the possible admitted row. -/
def steinerUnaryOriginalLateThinCandidateHalted (h : ℕ) (decision : OriginalThinLower) (candidate : OriginalThinUpper) :
    (OriginalThinHost h).Cfg := originalThinCfg h none decision candidate

private def originalThinThen {height : ℕ} {first middle last : (OriginalThinHost height).Cfg} {x y : ℕ}
    (before : OriginalThinRun first middle x) (after : OriginalThinRun middle last y) : OriginalThinRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem originalThinAtLow (decision : OriginalThinLower) (candidate : OriginalThinUpper) (i : Fin 57) :
    originalThinTapes decision candidate (originalThinLow i)=decision i := by
  simp [originalThinTapes,originalThinLow,Fin.castAddEmb_apply]
private theorem originalThinAtHigh (decision : OriginalThinLower) (candidate : OriginalThinUpper) (i : Fin 9) :
    originalThinTapes decision candidate (originalThinHigh i)=originalThinMask candidate i := by
  simp [originalThinTapes,originalThinHigh]
private theorem originalThinHighApart (i : Fin 57) (j : Fin 9) : originalThinLow i≠originalThinHigh j := by
  intro equal
  have ports : i.val=57+j.val := congrArg Fin.val equal
  omega
private theorem originalThinCandidateHigh (i : Fin 9) (route : i≠5) (archive : i≠6) :
    originalThinCandidateSlots i=originalThinHigh i := by
  have routeNumber : i.val≠5 := fun h => route (Fin.ext h)
  have archiveNumber : i.val≠6 := fun h => archive (Fin.ext h)
  apply Fin.ext
  change originalThinCandidatePortNumber i=57+i.val
  simp only [originalThinCandidatePortNumber,routeNumber,archiveNumber,ite_false]

private theorem originalThinMountDecision (decision : OriginalThinLower) :
    StackIndexEmbedding.tapesAt originalThinLow (fun i => (decision i).map id)
      (originalThinTapes (fun _ => []) (fun _ => []))=originalThinTapes decision (fun _ => []) := by
  funext p
  refine Fin.addCases (motive := fun p => StackIndexEmbedding.tapesAt originalThinLow (fun i => (decision i).map id)
    (originalThinTapes (fun _ => []) (fun _ => [])) p=originalThinTapes decision (fun _ => []) p) ?_ ?_ p
  · intro i
    change StackIndexEmbedding.tapesAt originalThinLow (fun j => (decision j).map id)
      (originalThinTapes (fun _ => []) (fun _ => [])) (originalThinLow i)=originalThinTapes decision (fun _ => []) (originalThinLow i)
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,originalThinAtLow]
  · intro i
    change StackIndexEmbedding.tapesAt originalThinLow (fun j => (decision j).map id)
      (originalThinTapes (fun _ => []) (fun _ => [])) (originalThinHigh i)=originalThinTapes decision (fun _ => []) (originalThinHigh i)
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun j => originalThinHighApart j i),originalThinAtHigh,originalThinAtHigh]

private theorem originalThinCandidateWiring (decision : OriginalThinLower) (candidate : OriginalThinUpper)
    (route : candidate 5=decision 48) (archive : candidate 6=decision 50) (i : Fin 9) :
    originalThinTapes decision candidate (originalThinCandidateSlots i)=candidate i := by
  by_cases isRoute : i=5
  · subst i
    change originalThinTapes decision candidate (originalThinLow 48)=_
    rw [originalThinAtLow,route]
  by_cases isArchive : i=6
  · subst i
    change originalThinTapes decision candidate (originalThinLow 50)=_
    rw [originalThinAtLow,archive]
  rw [originalThinCandidateHigh i isRoute isArchive,originalThinAtHigh]
  simp [originalThinMask,isRoute,isArchive]

private theorem originalThinMountCandidate (decision : OriginalThinLower) (candidate : OriginalThinUpper)
    (route : candidate 5=decision 48) (archive : candidate 6=decision 50) :
    StackIndexEmbedding.tapesAt originalThinCandidateSlots (fun i => (candidate i).map id)
      (originalThinTapes decision (fun _ => []))=originalThinTapes decision candidate := by
  funext p
  by_cases hit : ∃ i,originalThinCandidateSlots i=p
  · obtain ⟨i,rfl⟩ := hit
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,originalThinCandidateWiring decision candidate route archive]
  · have outside (i : Fin 9) : originalThinCandidateSlots i≠p := fun equal => hit ⟨i,equal⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    refine Fin.addCases (motive := fun p => (∀ i,originalThinCandidateSlots i≠p) →
      originalThinTapes decision (fun _ => []) p=originalThinTapes decision candidate p) ?_ ?_ p outside
    · intro i _
      change originalThinTapes decision (fun _ => []) (originalThinLow i)=originalThinTapes decision candidate (originalThinLow i)
      rw [originalThinAtLow,originalThinAtLow]
    · intro i absent
      change originalThinTapes decision (fun _ => []) (originalThinHigh i)=originalThinTapes decision candidate (originalThinHigh i)
      rw [originalThinAtHigh,originalThinAtHigh]
      by_cases isRoute : i=5
      · simp [originalThinMask,isRoute]
      by_cases isArchive : i=6
      · simp [originalThinMask,isArchive]
      exact (absent i (originalThinCandidateHigh i isRoute isArchive)).elim

private theorem originalThinInputChart (height : ℕ) (input : OriginalThinWord) :
    originalThinTapes (initList (OriginalThinDecision height) input).stk (fun _ => [])=
      (steinerUnaryOriginalLateThinCandidateStart height input).stk := by
  funext p
  refine Fin.addCases (motive := fun p => originalThinTapes (initList (OriginalThinDecision height) input).stk (fun _ => []) p=
    (steinerUnaryOriginalLateThinCandidateStart height input).stk p) ?_ ?_ p
  · intro i
    change originalThinTapes (initList (OriginalThinDecision height) input).stk (fun _ => []) (originalThinLow i)=_
    rw [originalThinAtLow]
    by_cases target : i=56
    · subst i
      rfl
    · have away : i≠(OriginalThinDecision height).k₀ := target
      have awayHigh : originalThinLow i≠56 := fun eq => target (originalThinLow.injective eq)
      simp only [initList,dite_eq_right away,steinerUnaryOriginalLateThinCandidateStart]
      exact (ite_eq_right (show Fin.castAdd 9 i≠(56 : OriginalThinPorts) from awayHigh)).symm
  · intro i
    change originalThinTapes (initList (OriginalThinDecision height) input).stk (fun _ => []) (originalThinHigh i)=_
    have away : originalThinHigh i≠56 := (originalThinHighApart 56 i).symm
    simp only [originalThinAtHigh,originalThinMask,steinerUnaryOriginalLateThinCandidateStart,ite_self]
    exact (ite_eq_right (show Fin.natAdd 57 i≠(56 : OriginalThinPorts) from away)).symm

private def originalThinReply {n : ℕ} (route : Option (SteinerLateIntervalRoute n)) : OriginalThinWord :=
  (route.map (fun mode => steinerUnaryLateIntervalRouteReply mode [])).getD []

private noncomputable def originalThinDecisionFinal (height : ℕ) {n : ℕ} (graph : List (OriginalThinArc n))
    (demand : OriginalThinArc n) (tape : List Bool) (suffix : OriginalThinWord) : (OriginalThinDecision height).Cfg :=
  let answer := steinerUnaryLateSeedStatusAnswer height graph tape
  let route := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
  steinerUnaryOriginalLateDecisionHalted height (originalThinReply route) (steinerUnaryOriginalLateGraph graph).reverse
    (steinerUnaryOriginalLateDemand demand).reverse (steinerLateSeedStatusTag answer.1::answer.2.1) answer.2.2 suffix

private noncomputable def originalThinDecisionRun {height n : ℕ} (graph : List (OriginalThinArc n))
    (demand : OriginalThinArc n) (tape : List Bool) (suffix : OriginalThinWord) :
    let first := encodeSteinerUnaryOriginalLateDecision graph demand tape suffix
    let last := originalThinDecisionFinal height graph demand tape suffix
    OriginalThinRun (steinerUnaryOriginalLateThinCandidateStart height first)
      (originalThinCfg height (some (.candidate OriginalThinCandidate.main)) last.stk (fun _ => []))
      ((steinerUnaryOriginalLateDecisionClock height).eval (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length) := by
  intro input last
  let first := initList (OriginalThinDecision height) input
  let rest := originalThinTapes (fun _ => []) (fun _ => [])
  let resume := OriginalThinLabel.candidate OriginalThinCandidate.main
  let mount := StackIndexEmbedding.mountedReturn originalThinLow originalThinDecisionTag resume rest
  have run := StackIndexEmbedding.mountedReturn_run originalThinLow originalThinDecisionTag resume rest
    (base:=(OriginalThinDecision height).m) (host:=originalThinProgram height) (fun _ => rfl)
    (steinerUnaryOriginalLateDecisionMachine_run height graph demand tape suffix)
  have entered : mount first=steinerUnaryOriginalLateThinCandidateStart height input := by
    apply congrArg (fun t : OriginalThinTapes => (⟨some (OriginalThinHost height).main,originalThinInitial,t⟩ : (OriginalThinHost height).Cfg))
    exact (originalThinMountDecision first.stk).trans (originalThinInputChart height input)
  have returned : mount last=originalThinCfg height (some resume) last.stk (fun _ => []) := by
    apply congrArg (fun t : OriginalThinTapes => (⟨some resume,originalThinInitial,t⟩ : (OriginalThinHost height).Cfg))
    exact originalThinMountDecision last.stk
  change OriginalThinRun (mount first) (mount last) _ at run
  rw [entered,returned] at run
  exact run

private theorem originalThinCandidateBlank (reply archive : OriginalThinWord) :
    originalThinMask (steinerUnaryLateThinCandidateStart reply archive).stk=fun _ => [] := by
  funext i
  rw [steinerUnaryLateThinCandidateStart_stk]
  simp [originalThinMask]
  split <;> simp_all

private noncomputable def originalThinCandidateRun {height n : ℕ} (demand : OriginalThinArc n)
    (mode : Option (SteinerLateIntervalRoute n)) (decision : OriginalThinLower)
    (route : decision 48=originalThinReply mode) (archive : decision 50=(steinerUnaryOriginalLateDemand demand).reverse) :
    let last := steinerUnaryLateThinCandidateFinal demand mode []
    OriginalThinRun (originalThinCfg height (some (.candidate OriginalThinCandidate.main)) decision (fun _ => []))
      (originalThinCfg height (some .finish) decision last.stk)
      (steinerUnaryLateThinCandidateClock.eval (steinerUnaryOriginalLateDemand demand).length) := by
  intro last
  let reply := originalThinReply mode
  let reversed := (steinerUnaryOriginalLateDemand demand).reverse
  let first := steinerUnaryLateThinCandidateStart reply reversed
  let rest := originalThinTapes decision (fun _ => [])
  let mount := StackIndexEmbedding.mountedReturn originalThinCandidateSlots originalThinCandidateTag .finish rest
  have run := StackIndexEmbedding.mountedReturn_run originalThinCandidateSlots originalThinCandidateTag .finish rest
    (base:=OriginalThinCandidate.m) (host:=originalThinProgram height) (fun _ => rfl)
    (steinerUnaryLateThinCandidateMachine_run demand mode [])
  have entered : mount first=originalThinCfg height (some (.candidate OriginalThinCandidate.main)) decision (fun _ => []) := by
    apply congrArg (fun t : OriginalThinTapes => (⟨some (.candidate OriginalThinCandidate.main),originalThinInitial,t⟩ : (OriginalThinHost height).Cfg))
    have routeAt : first.stk 5=decision 48 := route.symm
    have archiveAt : first.stk 6=decision 50 := archive.symm
    refine (originalThinMountCandidate decision first.stk routeAt archiveAt).trans ?_
    have emptyMask : originalThinMask (fun _ => [])=fun _ => [] := by
      funext i
      simp [originalThinMask]
    unfold originalThinTapes
    rw [originalThinCandidateBlank,emptyMask]
  have returned : mount last=originalThinCfg height (some .finish) decision last.stk := by
    apply congrArg (fun t : OriginalThinTapes => (⟨some .finish,originalThinInitial,t⟩ : (OriginalThinHost height).Cfg))
    obtain ⟨sameRoute,sameArchive,_⟩ := steinerUnaryLateThinCandidateFinal_fields demand mode []
    exact originalThinMountCandidate decision last.stk (sameRoute.trans route.symm) (sameArchive.trans archive.symm)
  change OriginalThinRun (mount first) (mount last) _ at run
  rw [entered,returned] at run
  exact run

/-- The final candidate row follows the saved seed and live decision archives. -/
noncomputable def steinerUnaryOriginalLateThinCandidateFinal (height : ℕ) {n : ℕ} (graph : List (OriginalThinArc n))
    (demand : OriginalThinArc n) (tape : List Bool) (suffix : OriginalThinWord) : (OriginalThinHost height).Cfg :=
  let decision := originalThinDecisionFinal height graph demand tape suffix
  let route := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
  let candidate := steinerUnaryLateThinCandidateFinal demand route []
  steinerUnaryOriginalLateThinCandidateHalted height decision.stk candidate.stk

/-- The native thin output is the exact bare row on tape 64, or the empty word. -/
theorem steinerUnaryOriginalLateThinCandidateFinal_row (height : ℕ) {n : ℕ} (graph : List (OriginalThinArc n))
    (demand : OriginalThinArc n) (tape : List Bool) (suffix : OriginalThinWord) :
    (steinerUnaryOriginalLateThinCandidateFinal height graph demand tape suffix).stk 64=
      encodeSteinerUnaryCutRowStream (steinerUnaryLateThinCandidateRows demand (steinerUnaryOriginalLateDecisionAnswer height graph demand tape)) := by
  let decision := originalThinDecisionFinal height graph demand tape suffix
  let mode := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
  let candidate := steinerUnaryLateThinCandidateFinal demand mode []
  change originalThinTapes decision.stk candidate.stk (originalThinHigh 7)=_
  rw [originalThinAtHigh]
  exact (steinerUnaryLateThinCandidateFinal_fields demand mode []).2.2

/-- Charge the original routing and the native thin candidate gate. -/
noncomputable def steinerUnaryOriginalLateThinCandidateClock (height : ℕ) : Polynomial ℕ :=
  steinerUnaryOriginalLateDecisionClock height+steinerUnaryLateThinCandidateClock+Polynomial.C 1

/-- Decide one original vertex pair using the actual saved finite tape and emit its thin candidate. -/
noncomputable def steinerUnaryOriginalLateThinCandidateMachine_run (height : ℕ) {n : ℕ} (graph : List (OriginalThinArc n))
    (demand : OriginalThinArc n) (tape : List Bool) (suffix : OriginalThinWord) :
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape suffix
    let width := (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length
    OriginalThinRun (steinerUnaryOriginalLateThinCandidateStart height input)
      (steinerUnaryOriginalLateThinCandidateFinal height graph demand tape suffix)
      ((steinerUnaryOriginalLateThinCandidateClock height).eval width) := by
  intro input width
  let decision := originalThinDecisionFinal height graph demand tape suffix
  let mode := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
  let candidate := steinerUnaryLateThinCandidateFinal demand mode []
  have routed := originalThinDecisionRun (height:=height) graph demand tape suffix
  have emit := originalThinCandidateRun (height:=height) demand mode decision.stk rfl rfl
  have stop : OriginalThinRun (originalThinCfg height (some .finish) decision.stk candidate.stk)
      (steinerUnaryOriginalLateThinCandidateFinal height graph demand tape suffix) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := originalThinThen (originalThinThen routed emit) stop
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  have fits : (steinerUnaryOriginalLateDemand demand).length≤width := by
    simp only [width,encodeSteinerUnaryOriginalLateDecision,List.length_append,List.length_cons,List.length_nil]
    omega
  change (steinerUnaryOriginalLateDecisionClock height).eval width+
    steinerUnaryLateThinCandidateClock.eval (steinerUnaryOriginalLateDemand demand).length+1≤_
  simp only [steinerUnaryOriginalLateThinCandidateClock,steinerUnaryLateThinCandidateClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
