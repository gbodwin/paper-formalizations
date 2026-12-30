import OnlineReachabilityPreservers.SteinerUnaryLateHubAdmissionMachine

/-! Test an original arrival against current hub purchases and emit only its newly admitted legs. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HubStepArc (n : ℕ) := Fin n × Fin n
private abbrev HubStepSymbol := SteinerGraphSeedStartSymbol
private abbrev HubStepWord := List HubStepSymbol
private abbrev HubStepPrior := steinerUnaryLateHubPriorMachine
private abbrev HubStepAdmission := steinerUnaryLateHubAdmissionMachine
private abbrev HubStepPorts := Fin (396+8)
private def hubStepDivider : HubStepSymbol := steinerGraphSeedEarlyDivider

private instance : Fintype HubStepSymbol := HubStepPrior.Γk₀Fin
private instance : Fintype HubStepPrior.Λ := HubStepPrior.ΛFin
private instance : Fintype HubStepPrior.σ := HubStepPrior.σFin
private instance : Fintype HubStepAdmission.Λ := HubStepAdmission.ΛFin
private instance : Fintype HubStepAdmission.σ := HubStepAdmission.σFin

private inductive HubStepLabel where
  | mark | copy | restore
  | prior (state : HubStepPrior.Λ)
  | copyFlag
  | admission (state : HubStepAdmission.Λ)
  | finish
  deriving Fintype

private abbrev HubStepRegister := Option HubStepSymbol × HubStepPrior.σ × HubStepAdmission.σ
private abbrev HubStepCode := StackMachineTag.Program HubStepPorts HubStepSymbol HubStepLabel HubStepRegister
private def hubStepInitial : HubStepRegister := (none,HubStepPrior.initialState,HubStepAdmission.initialState)
private def hubStepRecord (seen : Option HubStepSymbol) : HubStepRegister := (seen,hubStepInitial.2)

private def hubStepLow : Fin 396 ↪ HubStepPorts := Fin.castAddEmb 8
private def hubStepHigh : Fin 8 ↪ HubStepPorts := Fin.natAddEmb 396

private def hubStepPriorTag : StackMachineTag HubStepSymbol HubStepSymbol
    HubStepPrior.Λ HubStepLabel HubStepPrior.σ HubStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,state,HubStepAdmission.initialState)
  readRegister := fun state => state.2.1
  writeLabel := .prior
  read_written_symbol _ := rfl
  read_written_register _ := rfl
private def hubStepAdmissionTag : StackMachineTag HubStepSymbol HubStepSymbol
    HubStepAdmission.Λ HubStepLabel HubStepAdmission.σ HubStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,HubStepPrior.initialState,state)
  readRegister := fun state => state.2.2
  writeLabel := .admission
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hubStepCopy : StackWordCopy HubStepPorts HubStepSymbol HubStepLabel HubStepRegister where
  source := hubStepHigh 1
  scratch := hubStepHigh 7
  destination := hubStepLow 353
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some (.prior HubStepPrior.main)
  initial := hubStepInitial
  record := hubStepRecord
  read := Prod.fst
  read_record _ := rfl

private def hubStepProgram : HubStepLabel → HubStepCode
  | .mark => push (hubStepLow 353) (fun _ => hubStepDivider) (goto fun _ => .copy)
  | .copy => hubStepCopy.scanCode
  | .restore => hubStepCopy.restorePart.code
  | .prior state => StackIndexEmbedding.statement hubStepLow <|
      hubStepPriorTag.returningStatement .copyFlag (HubStepPrior.m state)
  | .copyFlag => peek (hubStepLow 390) (fun _ seen => hubStepRecord seen) <|
      push (hubStepHigh 7) (fun state => state.1.getD default) <|
        load (fun _ => hubStepInitial) (goto fun _ => .admission HubStepAdmission.main)
  | .admission state => StackIndexEmbedding.statement hubStepHigh <|
      hubStepAdmissionTag.returningStatement .finish (HubStepAdmission.m state)
  | .finish => pop (hubStepHigh 7) (fun _ _ => hubStepInitial) halt

/-- Compute prior coverage for the very request in the live late reply and guard its two hub legs. -/
abbrev steinerUnaryLateHubStepMachine : FinTM2 where
  K := HubStepPorts
  k₀ := hubStepLow HubStepPrior.k₀
  k₁ := hubStepHigh 2
  Γ _ := HubStepSymbol
  Λ := HubStepLabel
  σ := HubStepRegister
  main := .mark
  initialState := hubStepInitial
  m := hubStepProgram

private abbrev HubStepHost := steinerUnaryLateHubStepMachine
private abbrev HubStepTapes := HubStepPorts → HubStepWord
private abbrev HubStepLower := Fin 396 → HubStepWord
private def hubStepHigher (route archive left right : HubStepWord) (flag : HubStepWord := []) : Fin 8 → HubStepWord :=
  ![route,archive,left,right,[],[],[],flag]
private def hubStepTapes (lower : HubStepLower) (route archive left right : HubStepWord) (flag : HubStepWord := []) : HubStepTapes :=
  Fin.addCases lower (hubStepHigher route archive left right flag)
private def hubStepCfg (label : Option HubStepLabel) (lower : HubStepLower) (route archive left right : HubStepWord)
    (flag : HubStepWord := []) : HubStepHost.Cfg :=
  ⟨label,hubStepInitial,hubStepTapes lower route archive left right flag⟩
private abbrev HubStepRun (first last : HubStepHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime HubStepHost.step first (some last) ticks

/-- Supply the raw graph, prior chronological leg streams, and the original request's live route and reversed word. -/
def steinerUnaryLateHubStepStart (graph incoming outgoing route archive suffix : HubStepWord) : HubStepHost.Cfg :=
  hubStepCfg (some .mark) (steinerUnaryLateHubPriorStart graph incoming outgoing [] suffix).stk route archive [] []

/-- Keep the prior purchases, query reply, and router data, with both newly admitted leg lists. -/
def steinerUnaryLateHubStepHalted (lower : HubStepLower) (route archive left right : HubStepWord) : HubStepHost.Cfg :=
  hubStepCfg none lower route archive left right

private def hubStepThen {first middle last : HubStepHost.Cfg} {x y : ℕ}
    (before : HubStepRun first middle x) (after : HubStepRun middle last y) : HubStepRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem hubStepAtLow (s : HubStepLower) (route archive left right flag : HubStepWord) (i : Fin 396) :
    hubStepTapes s route archive left right flag (hubStepLow i)=s i := by simp [hubStepTapes,hubStepLow,Fin.castAddEmb_apply]
private theorem hubStepAtHigh (s : HubStepLower) (route archive left right flag : HubStepWord) (i : Fin 8) :
    hubStepTapes s route archive left right flag (hubStepHigh i)=hubStepHigher route archive left right flag i := by
  simp [hubStepTapes,hubStepHigh]

private theorem hubStepTapesExt (a b : HubStepTapes)
    (left : ∀ i, a (hubStepLow i)=b (hubStepLow i)) (right : ∀ i, a (hubStepHigh i)=b (hubStepHigh i)) : a=b := by
  funext p
  exact Fin.addCases (motive := fun p => a p=b p) left right p

set_option maxRecDepth 4096 in
/-- Before the router fills its two fields, only the original graph and the prior history tapes are in use. -/
theorem steinerUnaryLateHubStepStart_empty_reply_stk (graph incoming outgoing suffix : HubStepWord) :
    (steinerUnaryLateHubStepStart graph incoming outgoing [] [] suffix).stk=fun p =>
      if p=52 then suffix else if p=63 then incoming else if p=236 then outgoing else if p=346 then graph else [] := by
  let lower : HubStepLower := (steinerUnaryLateHubPriorStart graph incoming outgoing [] suffix).stk
  change hubStepTapes lower [] [] [] []=_
  apply hubStepTapesExt
  · intro i
    have atTail : hubStepLow i=52 ↔ i=52 := by
      change hubStepLow i=hubStepLow 52 ↔ i=52
      exact hubStepLow.injective.eq_iff
    have atIncoming : hubStepLow i=63 ↔ i=63 := by
      change hubStepLow i=hubStepLow 63 ↔ i=63
      exact hubStepLow.injective.eq_iff
    have atOutgoing : hubStepLow i=236 ↔ i=236 := by
      change hubStepLow i=hubStepLow 236 ↔ i=236
      exact hubStepLow.injective.eq_iff
    have atGraph : hubStepLow i=346 ↔ i=346 := by
      change hubStepLow i=hubStepLow 346 ↔ i=346
      exact hubStepLow.injective.eq_iff
    have known := congrFun (steinerUnaryLateHubPriorStart_stk graph incoming outgoing [] suffix) i
    change lower i=(if i=52 then suffix else if i=63 then incoming else if i=236 then outgoing else if i=346 then graph
      else if i=353 then [] else []) at known
    simp only [hubStepAtLow,known,atTail,atIncoming,atOutgoing,atGraph,ite_self]
  · intro i
    have apart (j : Fin 396) : hubStepHigh i≠hubStepLow j := by
      intro same
      have values : 396+i.val=j.val := congrArg Fin.val same
      omega
    rw [hubStepAtHigh]
    simp only [show hubStepHigh i≠52 from apart 52,show hubStepHigh i≠63 from apart 63,
      show hubStepHigh i≠236 from apart 236,show hubStepHigh i≠346 from apart 346,ite_false]
    fin_cases i <;> rfl

set_option maxRecDepth 4096 in
/-- Write the actual copied original graph without changing the live request or past legs. -/
theorem steinerUnaryLateHubStepStart_set_raw (graph incoming outgoing route archive suffix word : HubStepWord) :
    Function.update (steinerUnaryLateHubStepStart graph incoming outgoing route archive suffix).stk 346 word=
      (steinerUnaryLateHubStepStart word incoming outgoing route archive suffix).stk := by
  let original : HubStepLower := (steinerUnaryLateHubPriorStart graph incoming outgoing [] suffix).stk
  let replaced : HubStepLower := (steinerUnaryLateHubPriorStart word incoming outgoing [] suffix).stk
  let other : Fin 8 → HubStepWord := hubStepHigher route archive [] [] []
  change Function.update (hubStepTapes original route archive [] []) (hubStepLow 346) word=
    hubStepTapes replaced route archive [] []
  have moved : Function.update (hubStepTapes original route archive [] []) (hubStepLow 346) word=
      hubStepTapes (Function.update original 346 word) route archive [] [] :=
    StackIndexEmbedding.update_addCases_left (m:=396) (n:=8) (A:=HubStepWord) original other 346 word
  exact moved.trans (congrArg (fun lower : HubStepLower => hubStepTapes lower route archive [] [])
    (steinerUnaryLateHubPriorStart_set_raw graph incoming outgoing [] suffix word))

/-- The late decoder may place its route and reversed request on these two tapes. -/
theorem steinerUnaryLateHubStepStart_reply (graph incoming outgoing route archive suffix : HubStepWord) :
    let first := steinerUnaryLateHubStepStart graph incoming outgoing route archive suffix
    first.stk 396=route ∧ first.stk 397=archive := by
  intro first
  constructor
  · change hubStepTapes (steinerUnaryLateHubPriorStart graph incoming outgoing [] suffix).stk route archive [] [] [] (hubStepHigh 0)=_
    rw [hubStepAtHigh]
    rfl
  · change hubStepTapes (steinerUnaryLateHubPriorStart graph incoming outgoing [] suffix).stk route archive [] [] [] (hubStepHigh 1)=_
    rw [hubStepAtHigh]
    rfl

/-- Receiving the live late reply changes only its route and request tapes. -/
theorem steinerUnaryLateHubStepStart_reply_other (graph incoming outgoing route archive suffix : HubStepWord) (p : Fin 404)
    (outsideRoute : p≠396) (outsideRequest : p≠397) :
    (steinerUnaryLateHubStepStart graph incoming outgoing [] [] suffix).stk p=
      (steinerUnaryLateHubStepStart graph incoming outgoing route archive suffix).stk p := by
  let low := (steinerUnaryLateHubPriorStart graph incoming outgoing [] suffix).stk
  change hubStepTapes low [] [] [] [] [] p=hubStepTapes low route archive [] [] [] p
  apply Fin.addCases (motive := fun p => p≠396 → p≠397 → hubStepTapes low [] [] [] [] [] p=hubStepTapes low route archive [] [] [] p)
    ?_ ?_ p outsideRoute outsideRequest
  · intro i _ _
    rw [show Fin.castAdd 8 i=hubStepLow i from rfl,hubStepAtLow,hubStepAtLow]
  · intro i noRoute noRequest
    rw [show Fin.natAdd 396 i=hubStepHigh i from rfl,hubStepAtHigh,hubStepAtHigh]
    fin_cases i <;> first | exact (noRoute rfl).elim | exact (noRequest rfl).elim | rfl

private theorem hubStepSetQueue (s : HubStepLower) (route archive left right word : HubStepWord) :
    Function.update (hubStepTapes s route archive left right) (hubStepLow 353) word=
      hubStepTapes (Function.update s 353 word) route archive left right := by
  funext p
  refine Fin.addCases (motive := fun p => Function.update (hubStepTapes s route archive left right) (hubStepLow 353) word p=
    hubStepTapes (Function.update s 353 word) route archive left right [] p) ?_ ?_ p
  · intro i
    change Function.update (hubStepTapes s route archive left right) (hubStepLow 353) word (hubStepLow i)=
      hubStepTapes (Function.update s 353 word) route archive left right [] (hubStepLow i)
    by_cases same : i=353
    · subst i
      simp only [Function.update_self,hubStepAtLow]
    · have apart : hubStepLow i≠hubStepLow 353 := fun h => same (hubStepLow.injective h)
      simp only [Function.update_of_ne apart,hubStepAtLow,Function.update_of_ne same]
  · intro i
    have apart : hubStepHigh i≠hubStepLow 353 := by
      intro same
      have values : 396+i.val=353 := congrArg Fin.val same
      omega
    change Function.update (hubStepTapes s route archive left right) (hubStepLow 353) word (hubStepHigh i)=
      hubStepTapes (Function.update s 353 word) route archive left right [] (hubStepHigh i)
    simp only [Function.update_of_ne apart,hubStepAtHigh]

private def hubStepPrepare (graph incoming outgoing route archive suffix : HubStepWord) :
    let input := archive.reverse++[hubStepDivider]
    let ready := steinerUnaryLateHubPriorStart graph incoming outgoing input suffix
    HubStepRun (steinerUnaryLateHubStepStart graph incoming outgoing route archive suffix)
      (hubStepCfg (some (.prior HubStepPrior.main)) ready.stk route archive [] []) (2*archive.length+3) := by
  intro input ready
  let before := steinerUnaryLateHubPriorStart graph incoming outgoing [] suffix
  let marked := steinerUnaryLateHubPriorStart graph incoming outgoing [hubStepDivider] suffix
  have insert : HubStepRun (steinerUnaryLateHubStepStart graph incoming outgoing route archive suffix)
      (hubStepCfg (some .copy) marked.stk route archive [] []) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some .copy,hubStepInitial,Function.update (hubStepTapes before.stk route archive [] []) (hubStepLow 353)
      (hubStepDivider::hubStepTapes before.stk route archive [] [] [] (hubStepLow 353))⟩ : HubStepHost.Cfg)=_
    rw [hubStepAtLow,show before.stk 353=[] from steinerUnaryLateHubPriorStart_queue graph incoming outgoing [] suffix,
      hubStepSetQueue,steinerUnaryLateHubPriorStart_set_queue]
    rfl
  let tapes := hubStepTapes marked.stk route archive [] []
  have source : tapes hubStepCopy.source=archive := by
    change hubStepTapes marked.stk route archive [] [] [] (hubStepHigh 1)=_
    rw [hubStepAtHigh]
    rfl
  have scratch : tapes hubStepCopy.scratch=[] := by
    change hubStepTapes marked.stk route archive [] [] [] (hubStepHigh 7)=_
    rw [hubStepAtHigh]
    rfl
  have deliver := hubStepCopy.run (host := hubStepProgram) rfl rfl archive tapes source scratch
  change HubStepRun (hubStepCfg (some .copy) marked.stk route archive [] [])
    ⟨some (.prior HubStepPrior.main),hubStepInitial,Function.update tapes (hubStepLow 353)
      (archive.reverse++tapes (hubStepLow 353))⟩ (2*archive.length+2) at deliver
  rw [show tapes (hubStepLow 353)=[hubStepDivider] from (hubStepAtLow _ _ _ _ _ _ _).trans
    (steinerUnaryLateHubPriorStart_queue graph incoming outgoing [hubStepDivider] suffix)] at deliver
  simp only [tapes,hubStepSetQueue] at deliver
  have placed : Function.update marked.stk 353 input=ready.stk :=
    steinerUnaryLateHubPriorStart_set_queue graph incoming outgoing [hubStepDivider] input suffix
  change HubStepRun (hubStepCfg (some .copy) marked.stk route archive [] [])
    (hubStepCfg (some (.prior HubStepPrior.main)) (Function.update marked.stk 353 input) route archive [] []) (2*archive.length+2) at deliver
  rw [placed] at deliver
  have all := hubStepThen insert deliver
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem hubStepMountPrior (s : HubStepLower) (route archive : HubStepWord) :
    StackIndexEmbedding.tapesAt hubStepLow (fun i => (s i).map id) (hubStepTapes (fun _ => []) route archive [] [])=
      hubStepTapes s route archive [] [] := by
  apply StackIndexEmbedding.tapesAt_map_id _ s _ _ (fun i => (hubStepAtLow s route archive [] [] [] i).symm)
  intro p outside
  apply Fin.addCases (motive := fun p => (∀ i, hubStepLow i≠p) →
    hubStepTapes (fun _ => []) route archive [] [] [] p=hubStepTapes s route archive [] [] [] p) ?_ ?_ p outside
  · intro i missing
    exact (missing i rfl).elim
  · intro i _
    rw [show Fin.natAdd 396 i=hubStepHigh i from rfl,hubStepAtHigh,hubStepAtHigh]

private theorem hubStepMountAdmission (s : HubStepLower) (route archive left right flag : HubStepWord)
    (child : Fin 8 → HubStepWord) (atSlots : child=hubStepHigher route archive left right flag) :
    StackIndexEmbedding.tapesAt hubStepHigh (fun i => (child i).map id) (hubStepTapes s [] [] [] [])=
      hubStepTapes s route archive left right flag := by
  apply StackIndexEmbedding.tapesAt_map_id _ child _ _ (fun i => (congrFun atSlots i).trans
    (hubStepAtHigh s route archive left right flag i).symm)
  intro p outside
  apply Fin.addCases (motive := fun p => (∀ i, hubStepHigh i≠p) →
    hubStepTapes s [] [] [] [] [] p=hubStepTapes s route archive left right flag p) ?_ ?_ p outside
  · intro i _
    rw [show Fin.castAdd 8 i=hubStepLow i from rfl,hubStepAtLow,hubStepAtLow]
  · intro i missing
    exact (missing i rfl).elim

private noncomputable def hubStepRunPrior {n : ℕ} (graph incoming outgoing : List (HubStepArc n))
    (demand : HubStepArc n) (route archive suffix : HubStepWord) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let left := encodeSteinerUnaryCutRowStream incoming
    let right := encodeSteinerUnaryCutRowStream outgoing
    let queue := encodeSteinerUnaryGraphReachBatch [demand] []
    let first := steinerUnaryLateHubPriorStart raw left right queue suffix
    let last := steinerUnaryLateHubPriorFinal graph incoming outgoing [demand] suffix []
    HubStepRun (hubStepCfg (some (.prior HubStepPrior.main)) first.stk route archive [] [])
      (hubStepCfg (some .copyFlag) last.stk route archive [] [])
      (steinerUnaryLateHubPriorClock.eval (raw.length+left.length+right.length+(encodeSteinerUnaryCutRowStream [demand]).length)) := by
  intro raw left right queue first last
  let resume := HubStepLabel.copyFlag
  let extra := hubStepTapes (fun _ => []) route archive [] []
  let mount := StackIndexEmbedding.mountedReturn hubStepLow hubStepPriorTag resume extra
  have child := StackIndexEmbedding.mountedReturn_run hubStepLow hubStepPriorTag resume extra
    (base := HubStepPrior.m) (host := hubStepProgram) (fun _ => rfl)
    (steinerUnaryLateHubPriorMachine_run graph incoming outgoing [demand] suffix [])
  have entered : mount first=hubStepCfg (some (.prior HubStepPrior.main)) first.stk route archive [] [] := by
    apply congrArg (fun t : HubStepTapes => (⟨some (.prior HubStepPrior.main),hubStepInitial,t⟩ : HubStepHost.Cfg))
    exact hubStepMountPrior first.stk route archive
  have returned : mount last=hubStepCfg (some resume) last.stk route archive [] [] := by
    apply congrArg (fun t : HubStepTapes => (⟨some resume,hubStepInitial,t⟩ : HubStepHost.Cfg))
    exact hubStepMountPrior last.stk route archive
  change HubStepRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

/-- Update a high port without recalculating any of the low bank. -/
private theorem hubStepUpdateHigh {m n : ℕ} {A : Type} (low : Fin m → A) (high : Fin n → A)
    (port : Fin n) (value : A) :
    Function.update (Fin.addCases (motive := fun _ => A) low high) (Fin.natAdd m port) value=
      Fin.addCases (motive := fun _ => A) low (Function.update high port value) := by
  funext p
  refine Fin.addCases (motive := fun p => Function.update (Fin.addCases (motive := fun _ => A) low high)
    (Fin.natAdd m port) value p=Fin.addCases (motive := fun _ => A) low (Function.update high port value) p) ?_ ?_ p
  · intro i
    have apart : Fin.castAdd n i≠Fin.natAdd m port := by
      intro same
      have values : i.val=m+port.val := congrArg Fin.val same
      omega
    simp only [Function.update_of_ne apart,Fin.addCases_left]
  · intro i
    by_cases same : i=port
    · subst i
      simp only [Function.update_self,Fin.addCases_right]
    · have apart : Fin.natAdd m i≠Fin.natAdd m port := by
        intro equal
        have values : m+i.val=m+port.val := congrArg Fin.val equal
        exact same (Fin.ext (by omega))
      simp only [Function.update_of_ne apart,Fin.addCases_right,Function.update_of_ne same]

private theorem hubStepHigherSetFlag (reply archive left right flag word : HubStepWord) :
    Function.update (hubStepHigher reply archive left right flag) 7 word=
      hubStepHigher reply archive left right word := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 4096 in
private theorem hubStepSetFlag (s : HubStepLower) (reply archive left right flag word : HubStepWord) :
    Function.update (hubStepTapes s reply archive left right flag) (hubStepHigh 7) word=
      hubStepTapes s reply archive left right word :=
  (hubStepUpdateHigh (m:=396) (n:=8) s (hubStepHigher reply archive left right flag) 7 word).trans
    (congrArg (Fin.addCases (motive := fun _ => HubStepWord) s) (hubStepHigherSetFlag reply archive left right flag word))

private def hubStepCopyFlag (s : HubStepLower) (reply archive : HubStepWord) (served : Bool)
    (live : s 390=encodeSteinerUnaryGraphReachFlag served) :
    HubStepRun (hubStepCfg (some .copyFlag) s reply archive [] [])
      (hubStepCfg (some (.admission HubStepAdmission.main)) s reply archive [] [] (encodeSteinerUnaryGraphReachFlag served)) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let tapes := hubStepTapes s reply archive [] [] []
  change some (⟨some (.admission HubStepAdmission.main),hubStepInitial,Function.update tapes (hubStepHigh 7)
    ((tapes (hubStepLow 390)).head?.getD default::tapes (hubStepHigh 7))⟩ : HubStepHost.Cfg)=_
  rw [show tapes (hubStepLow 390)=s 390 from hubStepAtLow s reply archive [] [] [] 390,live,
    show tapes (hubStepHigh 7)=[] from hubStepAtHigh s reply archive [] [] [] 7]
  change some (⟨some (.admission HubStepAdmission.main),hubStepInitial,
    Function.update (hubStepTapes s reply archive [] [] []) (hubStepHigh 7) (encodeSteinerUnaryGraphReachFlag served)⟩ : HubStepHost.Cfg)=_
  rw [hubStepSetFlag]
  rfl

private noncomputable def hubStepRunAdmission {n : ℕ} (demand : HubStepArc n) (route : Option (SteinerLateIntervalRoute n))
    (served : Bool) (s : HubStepLower) :
    let reply := (route.map (fun method => steinerUnaryLateIntervalRouteReply method [])).getD []
    let archive := (steinerUnaryOriginalLateDemand demand).reverse
    let legs := steinerUnaryLateHubAdmittedRows demand route served
    let left := encodeSteinerUnaryCutRowStream legs.1
    let right := encodeSteinerUnaryCutRowStream legs.2
    let flag := encodeSteinerUnaryGraphReachFlag served
    HubStepRun (hubStepCfg (some (.admission HubStepAdmission.main)) s reply archive [] [] flag)
      (hubStepCfg (some .finish) s reply archive left right flag)
      (steinerUnaryLateHubAdmissionClock.eval (reply.length+archive.length)) := by
  intro reply archive legs left right flag
  let first := steinerUnaryLateHubAdmissionStart reply archive flag
  let last := steinerUnaryLateHubAdmissionHalted reply archive left right flag
  let extra := hubStepTapes s [] [] [] []
  let mount := StackIndexEmbedding.mountedReturn hubStepHigh hubStepAdmissionTag .finish extra
  have child := StackIndexEmbedding.mountedReturn_run hubStepHigh hubStepAdmissionTag .finish extra
    (base := HubStepAdmission.m) (host := hubStepProgram) (fun _ => rfl) (steinerUnaryLateHubAdmissionMachine_run demand route served)
  have entered : mount first=hubStepCfg (some (.admission HubStepAdmission.main)) s reply archive [] [] flag := by
    apply congrArg (fun t : HubStepTapes => (⟨some (.admission HubStepAdmission.main),hubStepInitial,t⟩ : HubStepHost.Cfg))
    exact hubStepMountAdmission s reply archive [] [] flag first.stk (steinerUnaryLateHubAdmissionStart_stk reply archive flag)
  have returned : mount last=hubStepCfg (some .finish) s reply archive left right flag := by
    apply congrArg (fun t : HubStepTapes => (⟨some .finish,hubStepInitial,t⟩ : HubStepHost.Cfg))
    exact hubStepMountAdmission s reply archive left right flag last.stk (steinerUnaryLateHubAdmissionHalted_stk reply archive left right flag)
  change HubStepRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem hubStepClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Bound the original request framing, prior purchases, and coverage-gated hub-leg output. -/
noncomputable def steinerUnaryLateHubStepClock : Polynomial ℕ :=
  steinerUnaryLateHubPriorClock+steinerUnaryLateHubAdmissionClock+Polynomial.C 2*Polynomial.X+Polynomial.C 5

/-- The legs added by one late arrival after testing its coverage by previously purchased hub edges. -/
noncomputable def steinerUnaryLateHubStepRows {n : ℕ} (graph incoming outgoing : List (HubStepArc n))
    (demand : HubStepArc n) (route : Option (SteinerLateIntervalRoute n)) : List (HubStepArc n) × List (HubStepArc n) :=
  let bought := steinerUnaryLateHubPurchaseRows graph incoming outgoing
  let served := decide (demand.1 ∈ reaches bought.toFinset demand.2)
  steinerUnaryLateHubAdmittedRows demand route served

/-- The exact final state for one typed request and its late router result. -/
noncomputable def steinerUnaryLateHubStepFinal {n : ℕ} (graph incoming outgoing : List (HubStepArc n))
    (demand : HubStepArc n) (route : Option (SteinerLateIntervalRoute n)) (suffix : HubStepWord) : HubStepHost.Cfg :=
  let archive := (steinerUnaryOriginalLateDemand demand).reverse
  let reply := (route.map (fun method => steinerUnaryLateIntervalRouteReply method [])).getD []
  let prior := steinerUnaryLateHubPriorFinal graph incoming outgoing [demand] suffix []
  let legs := steinerUnaryLateHubStepRows graph incoming outgoing demand route
  steinerUnaryLateHubStepHalted prior.stk reply archive (encodeSteinerUnaryCutRowStream legs.1)
    (encodeSteinerUnaryCutRowStream legs.2)

/-- Read the incoming and outgoing additions in the original directions from the two output tapes. -/
theorem steinerUnaryLateHubStepFinal_legs {n : ℕ} (graph incoming outgoing : List (HubStepArc n))
    (demand : HubStepArc n) (route : Option (SteinerLateIntervalRoute n)) (suffix : HubStepWord) :
    let final := steinerUnaryLateHubStepFinal graph incoming outgoing demand route suffix
    let rows := steinerUnaryLateHubStepRows graph incoming outgoing demand route
    final.stk 398=encodeSteinerUnaryCutRowStream rows.1 ∧ final.stk 399=encodeSteinerUnaryCutRowStream rows.2 := by
  intro final rows
  let prior := steinerUnaryLateHubPriorFinal graph incoming outgoing [demand] suffix []
  let reply := (route.map (fun method => steinerUnaryLateIntervalRouteReply method [])).getD []
  let archive := (steinerUnaryOriginalLateDemand demand).reverse
  let left := encodeSteinerUnaryCutRowStream rows.1
  let right := encodeSteinerUnaryCutRowStream rows.2
  change (hubStepTapes prior.stk reply archive left right [] (hubStepHigh 2)=left) ∧
    (hubStepTapes prior.stk reply archive left right [] (hubStepHigh 3)=right)
  simp only [hubStepAtHigh]
  exact ⟨rfl,rfl⟩

/-- Compute the prior coverage flag from the exact archived original request and return only the newly admitted legs. -/
noncomputable def steinerUnaryLateHubStepMachine_run {n : ℕ} (graph incoming outgoing : List (HubStepArc n))
    (demand : HubStepArc n) (route : Option (SteinerLateIntervalRoute n)) (suffix : HubStepWord) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let left := encodeSteinerUnaryCutRowStream incoming
    let right := encodeSteinerUnaryCutRowStream outgoing
    let archive := (steinerUnaryOriginalLateDemand demand).reverse
    let reply := (route.map (fun method => steinerUnaryLateIntervalRouteReply method [])).getD []
    let prior := steinerUnaryLateHubPriorFinal graph incoming outgoing [demand] suffix []
    let bought := steinerUnaryLateHubPurchaseRows graph incoming outgoing
    let served := decide (demand.1 ∈ reaches bought.toFinset demand.2)
    let legs := steinerUnaryLateHubAdmittedRows demand route served
    let size := raw.length+left.length+right.length+archive.length+reply.length
    HubStepRun (steinerUnaryLateHubStepStart raw left right reply archive suffix)
      (steinerUnaryLateHubStepHalted prior.stk reply archive (encodeSteinerUnaryCutRowStream legs.1) (encodeSteinerUnaryCutRowStream legs.2))
      (steinerUnaryLateHubStepClock.eval size) := by
  intro raw left right archive reply prior bought served legs size
  have frame := hubStepPrepare raw left right reply archive suffix
  have queue : archive.reverse++[hubStepDivider]=encodeSteinerUnaryGraphReachBatch [demand] [] := by
    simp only [archive,List.reverse_reverse,steinerUnaryOriginalLateDemand_bare]
    rfl
  dsimp only at frame
  rw [queue] at frame
  have previous := hubStepRunPrior graph incoming outgoing demand reply archive suffix
  have flag : prior.stk 390=encodeSteinerUnaryGraphReachFlag served := by
    dsimp only [prior,steinerUnaryLateHubPriorFinal]
    rw [steinerUnaryLateHubPriorHalted_flags]
    rfl
  have copyFlag := hubStepCopyFlag prior.stk reply archive served flag
  have parts := hubStepRunAdmission demand route served prior.stk
  let emitLeft := encodeSteinerUnaryCutRowStream legs.1
  let emitRight := encodeSteinerUnaryCutRowStream legs.2
  let flagWord := encodeSteinerUnaryGraphReachFlag served
  have halt : HubStepRun (hubStepCfg (some .finish) prior.stk reply archive emitLeft emitRight flagWord)
      (steinerUnaryLateHubStepHalted prior.stk reply archive emitLeft emitRight) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    let tapes := hubStepTapes prior.stk reply archive emitLeft emitRight flagWord
    change some (⟨none,hubStepInitial,Function.update tapes (hubStepHigh 7) (tapes (hubStepHigh 7)).tail⟩ : HubStepHost.Cfg)=_
    rw [show tapes (hubStepHigh 7)=flagWord from hubStepAtHigh prior.stk reply archive emitLeft emitRight flagWord 7]
    change some (⟨none,hubStepInitial,Function.update (hubStepTapes prior.stk reply archive emitLeft emitRight flagWord)
      (hubStepHigh 7) []⟩ : HubStepHost.Cfg)=_
    rw [hubStepSetFlag]
    rfl
  have all := hubStepThen (hubStepThen (hubStepThen (hubStepThen frame previous) copyFlag) parts) halt
  have sameLength : (encodeSteinerUnaryCutRowStream [demand]).length=archive.length := by
    simp only [archive,List.length_reverse,steinerUnaryOriginalLateDemand_bare]
  have priorFits : raw.length+left.length+right.length+(encodeSteinerUnaryCutRowStream [demand]).length≤size := by
    rw [sameLength]
    exact Nat.le_add_right _ _
  have gateFits : reply.length+archive.length≤size := by dsimp only [size]; omega
  have archiveFits : archive.length≤size := by dsimp only [size]; omega
  have priorTick : steinerUnaryLateHubPriorClock.eval (raw.length+left.length+right.length+(encodeSteinerUnaryCutRowStream [demand]).length)≤
      steinerUnaryLateHubPriorClock.eval size := hubStepClockMono _ priorFits
  have gateTick : steinerUnaryLateHubAdmissionClock.eval (reply.length+archive.length)≤steinerUnaryLateHubAdmissionClock.eval size :=
    hubStepClockMono _ gateFits
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change (2*archive.length+3)+steinerUnaryLateHubPriorClock.eval (raw.length+left.length+right.length+(encodeSteinerUnaryCutRowStream [demand]).length)+1+
    steinerUnaryLateHubAdmissionClock.eval (reply.length+archive.length)+1≤steinerUnaryLateHubStepClock.eval size
  simp only [steinerUnaryLateHubStepClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
