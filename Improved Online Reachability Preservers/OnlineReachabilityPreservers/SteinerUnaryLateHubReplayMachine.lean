import OnlineReachabilityPreservers.SteinerUnaryOriginalLateHubStepMachine
import OnlineReachabilityPreservers.SteinerUnaryLateHubFrameMachine
import OnlineReachabilityPreservers.SteinerLateHubLegReplay
import OnlineReachabilityPreservers.SteinerStackDrain
import OnlineReachabilityPreservers.SteinerStackOutputSize

/-! Read the late requests in order and retain their two admitted hub-leg histories. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HubReplayArc (n : ℕ) := Fin n × Fin n
private abbrev HubReplayRows (n : ℕ) := List (HubReplayArc n) × List (HubReplayArc n)
private abbrev HubReplaySymbol := SteinerGraphSeedStartSymbol
private abbrev HubReplayWord := List HubReplaySymbol
private abbrev HubReplayFrame := steinerUnaryLateHubFrameMachine
private abbrev HubReplayStep (height : ℕ) := steinerUnaryOriginalLateHubStepMachine height
private abbrev HubReplayPorts := Fin (462+6)
private abbrev HubReplayTapes := HubReplayPorts → HubReplayWord
private abbrev HubReplayLower := Fin 462 → HubReplayWord

private instance : Fintype HubReplaySymbol := (HubReplayStep 0).Γk₀Fin
private instance : DecidableEq HubReplaySymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype HubReplayFrame.Λ := HubReplayFrame.ΛFin
private instance : Fintype (HubReplayStep 0).Λ := (HubReplayStep 0).ΛFin
private instance : Fintype (HubReplayStep 0).σ := (HubReplayStep 0).σFin

private inductive HubReplayLabel where
  | next
  | frame (state : HubReplayFrame.Λ)
  | copy (outgoing : Bool) | restore (outgoing : Bool)
  | step (state : (HubReplayStep 0).Λ)
  | collect (outgoing : Bool)
  | drain | clean
  deriving Fintype

private abbrev HubReplayRegister := Option HubReplaySymbol × (HubReplayStep 0).σ
private abbrev HubReplayCode := StackMachineTag.Program HubReplayPorts HubReplaySymbol HubReplayLabel HubReplayRegister
private def hubReplayInitial : HubReplayRegister := (none,(HubReplayStep 0).initialState)
private def hubReplayRecord (seen : Option HubReplaySymbol) : HubReplayRegister := (seen,hubReplayInitial.2)

private def hubReplayLow : Fin 462 ↪ HubReplayPorts := Fin.castAddEmb 6
private def hubReplayHigh : Fin 6 ↪ HubReplayPorts := Fin.natAddEmb 462
private def hubReplayFrameSlots : Fin 5 ↪ HubReplayPorts where
  toFun := ![hubReplayHigh 0,hubReplayHigh 1,hubReplayHigh 2,hubReplayLow 460,hubReplayHigh 3]
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide

private def hubReplayFrameTag : StackMachineTag HubReplaySymbol HubReplaySymbol
    HubReplayFrame.Λ HubReplayLabel HubReplayFrame.σ HubReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := hubReplayRecord
  readRegister := Prod.fst
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hubReplayStepTag : StackMachineTag HubReplaySymbol HubReplaySymbol
    (HubReplayStep 0).Λ HubReplayLabel (HubReplayStep 0).σ HubReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,state)
  readRegister := Prod.snd
  writeLabel := .step
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hubReplayDrainTag : StackMachineTag HubReplaySymbol HubReplaySymbol Unit HubReplayLabel
    HubReplayRegister HubReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel _ := .drain
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hubReplayHistoryPort (outgoing : Bool) : Fin 6 := if outgoing then 5 else 4
private def hubReplayStepInputPort (outgoing : Bool) : Fin 462 := if outgoing then 236 else 63
private def hubReplayStepOutputPort (outgoing : Bool) : Fin 462 := if outgoing then 399 else 398

private def hubReplayCopy (outgoing : Bool) : StackWordCopy HubReplayPorts HubReplaySymbol HubReplayLabel HubReplayRegister where
  source := hubReplayHigh (hubReplayHistoryPort outgoing)
  scratch := hubReplayHigh 3
  destination := hubReplayLow (hubReplayStepInputPort outgoing)
  source_scratch := by cases outgoing <;> decide
  source_destination := by cases outgoing <;> decide
  scratch_destination := by cases outgoing <;> decide
  scan := .copy outgoing
  restore := .restore outgoing
  after := some (if outgoing then .step (HubReplayStep 0).main else .copy true)
  initial := hubReplayInitial
  record := hubReplayRecord
  read := Prod.fst
  read_record _ := rfl

private def hubReplayCollect (outgoing : Bool) : StackPrefixMove HubReplayPorts HubReplaySymbol HubReplayLabel HubReplayRegister where
  source := hubReplayLow (hubReplayStepOutputPort outgoing)
  destination := hubReplayHigh (hubReplayHistoryPort outgoing)
  apart := by cases outgoing <;> decide
  delimiter := none
  insert := []
  again := .collect outgoing
  after := some (if outgoing then .drain else .collect true)
  initial := hubReplayInitial
  record := hubReplayRecord
  read := Prod.fst
  read_record _ := rfl

private def hubReplayDrain : StackTapeDrain (Fin 462) HubReplaySymbol Unit HubReplayRegister where
  ports := List.finRange 462
  complete := List.mem_finRange
  output := 460
  mark := steinerGraphSeedEarlyDivider
  again := ()
  initial := hubReplayInitial
  record := hubReplayRecord
  read := Prod.fst
  read_record _ := rfl

private def hubReplayProgram (height : ℕ) : HubReplayLabel → HubReplayCode
  | .next => peek (hubReplayHigh 0) (fun _ seen => hubReplayRecord seen) <|
      branch (fun reg => reg.1.isSome)
        (load (fun _ => hubReplayInitial) (goto fun _ => .frame HubReplayFrame.main))
        (load (fun _ => hubReplayInitial) halt)
  | .frame state => StackIndexEmbedding.statement hubReplayFrameSlots <|
      hubReplayFrameTag.returningStatement (.copy false) (HubReplayFrame.m state)
  | .copy outgoing => (hubReplayCopy outgoing).scanCode
  | .restore outgoing => (hubReplayCopy outgoing).restorePart.code
  | .step state => StackIndexEmbedding.statement hubReplayLow <|
      hubReplayStepTag.returningStatement (.collect false) ((HubReplayStep height).m state)
  | .collect outgoing => (hubReplayCollect outgoing).code
  | .drain => StackIndexEmbedding.statement hubReplayLow <| hubReplayDrainTag.returningStatement .clean hubReplayDrain.code
  | .clean => pop (hubReplayLow 460) (fun _ _ => hubReplayInitial) (goto fun _ => .next)

/-- Use one saved graph and seed throughout the chronological late hub replay. -/
abbrev steinerUnaryLateHubReplayMachine (height : ℕ) : FinTM2 where
  K := HubReplayPorts
  k₀ := hubReplayHigh 0
  k₁ := hubReplayHigh 5
  Γ _ := HubReplaySymbol
  Λ := HubReplayLabel
  σ := HubReplayRegister
  main := .next
  initialState := hubReplayInitial
  m := hubReplayProgram height

private abbrev HubReplayHost := steinerUnaryLateHubReplayMachine
private structure HubReplayFields where
  queue : HubReplayWord
  seed : HubReplayWord
  incoming : HubReplayWord
  outgoing : HubReplayWord

private def hubReplayFields (f : HubReplayFields) : Fin 6 → HubReplayWord := ![f.queue,[],f.seed,[],f.incoming,f.outgoing]
private def hubReplayTapes (lower : HubReplayLower) (upper : HubReplayFields) : HubReplayTapes :=
  Fin.addCases lower (hubReplayFields upper)
private def hubReplayCfg (height : ℕ) (label : Option HubReplayLabel) (lower : HubReplayLower)
    (upper : HubReplayFields) : (HubReplayHost height).Cfg := ⟨label,hubReplayInitial,hubReplayTapes lower upper⟩
private abbrev HubReplayRun {height : ℕ} (first last : (HubReplayHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (HubReplayHost height).step first (some last) ticks

/-- Histories enter as separate reversed chronological byte streams. -/
def steinerUnaryLateHubReplayStart (height : ℕ) (queue seed incoming outgoing : HubReplayWord) : (HubReplayHost height).Cfg :=
  hubReplayCfg height (some .next) (fun _ => []) {queue,seed,incoming,outgoing}

/-- Return both reversed chronological histories and retain the original graph-and-seed word. -/
def steinerUnaryLateHubReplayHalted (height : ℕ) (seed incoming outgoing : HubReplayWord) : (HubReplayHost height).Cfg :=
  hubReplayCfg height none (fun _ => []) {queue := [],seed,incoming,outgoing}

set_option maxRecDepth 4096 in
/-- A caller can reuse the original graph and seed and both replayed histories on their saved tapes. -/
theorem steinerUnaryLateHubReplayHalted_fields (height : ℕ) (seed left right : HubReplayWord) :
    let last := steinerUnaryLateHubReplayHalted height seed left right
    last.stk 464=seed ∧ last.stk 466=left ∧ last.stk 467=right := ⟨rfl,rfl,rfl⟩

/-- Apply precisely the two new legs of one late decision to the two ordered histories. -/
noncomputable def steinerUnaryLateHubReplayStep {n : ℕ} (height : ℕ) (graph : List (HubReplayArc n)) (tape : List Bool)
    (history : HubReplayRows n) (demand : HubReplayArc n) : HubReplayRows n :=
  let route := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
  let legs := steinerUnaryLateHubStepRows graph history.1 history.2 demand route
  (history.1++legs.1,history.2++legs.2)

/-- Fold the exact finite-tape hub decision and coverage check over the revealed suffix. -/
noncomputable def steinerUnaryLateHubReplayRows {n : ℕ} (height : ℕ) (graph : List (HubReplayArc n))
    (tape : List Bool) (history : HubReplayRows n) (requests : List (HubReplayArc n)) : HubReplayRows n :=
  requests.foldl (steinerUnaryLateHubReplayStep height graph tape) history

private def hubReplayThen {height : ℕ} {first middle last : (HubReplayHost height).Cfg} {x y : ℕ}
    (before : HubReplayRun first middle x) (after : HubReplayRun middle last y) : HubReplayRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem hubReplayAtLow (lower : HubReplayLower) (upper : HubReplayFields) (i : Fin 462) :
    hubReplayTapes lower upper (hubReplayLow i)=lower i := by simp [hubReplayTapes,hubReplayLow,Fin.castAddEmb_apply]
private theorem hubReplayAtHigh (lower : HubReplayLower) (upper : HubReplayFields) (i : Fin 6) :
    hubReplayTapes lower upper (hubReplayHigh i)=hubReplayFields upper i := by simp [hubReplayTapes,hubReplayHigh]

private theorem hubReplayTapesExt (a b : HubReplayTapes)
    (left : ∀ i, a (hubReplayLow i)=b (hubReplayLow i)) (right : ∀ i, a (hubReplayHigh i)=b (hubReplayHigh i)) : a=b := by
  funext p
  exact Fin.addCases (motive := fun p => a p=b p) left right p

private theorem hubReplaySelectAway (i : Fin 6) (j : Fin 462) : hubReplayHigh i≠hubReplayLow j := by
  intro same
  have values : 462+i.val=j.val := congrArg Fin.val same
  omega

private theorem hubReplaySetLow (lower : HubReplayLower) (upper : HubReplayFields) (i : Fin 462) (value : HubReplayWord) :
    Function.update (hubReplayTapes lower upper) (hubReplayLow i) value=
      hubReplayTapes (Function.update lower i value) upper :=
  StackIndexEmbedding.update_addCases_left (m:=462) (n:=6) lower (hubReplayFields upper) i value

private def hubReplayUpdateHistory (f : HubReplayFields) (outgoing : Bool) (word : HubReplayWord) : HubReplayFields :=
  if outgoing then {f with outgoing := word} else {f with incoming := word}

private theorem hubReplaySetHistory (lower : HubReplayLower) (f : HubReplayFields) (outgoing : Bool) (word : HubReplayWord) :
    Function.update (hubReplayTapes lower f) (hubReplayHigh (hubReplayHistoryPort outgoing)) word=
      hubReplayTapes lower (hubReplayUpdateHistory f outgoing word) := by
  apply hubReplayTapesExt
  · intro i
    simp only [Function.update_of_ne (hubReplaySelectAway _ i).symm,hubReplayAtLow]
  · intro i
    by_cases same : i=hubReplayHistoryPort outgoing
    · subst i
      rw [Function.update_self,hubReplayAtHigh]
      cases outgoing <;> rfl
    · have apart : hubReplayHigh i≠hubReplayHigh (hubReplayHistoryPort outgoing) :=
        fun equal => same (hubReplayHigh.injective equal)
      simp only [Function.update_of_ne apart,hubReplayAtHigh]
      cases outgoing <;> fin_cases i <;> first | rfl | exact (same rfl).elim

private theorem hubReplayMountLow (lower : HubReplayLower) (f : HubReplayFields) :
    StackIndexEmbedding.tapesAt hubReplayLow (fun i => (lower i).map id) (hubReplayTapes (fun _ => []) f)=
      hubReplayTapes lower f := by
  apply StackIndexEmbedding.tapesAt_map_id _ lower _ _ (fun i => (hubReplayAtLow lower f i).symm)
  intro p outside
  exact Fin.addCases (motive := fun p => (∀ i,hubReplayLow i≠p)→hubReplayTapes (fun _ => []) f p=hubReplayTapes lower f p)
    (fun i missing => (missing i rfl).elim) (fun _ _ => (hubReplayAtHigh _ _ _).trans (hubReplayAtHigh _ _ _).symm) p outside

private def hubReplayFrameBank (input : HubReplayWord) : HubReplayLower := Function.update (fun _ => []) 460 input

private theorem hubReplayFrameBlank : hubReplayFrameBank []=(fun _ => []) := Function.update_eq_self ..

private theorem hubReplayFrameMount (f : HubReplayFields) (input : HubReplayWord) (child : Fin 5 → HubReplayWord)
    (layout : child=![f.queue,[],f.seed,input,[]]) :
    StackIndexEmbedding.tapesAt hubReplayFrameSlots (fun i => (child i).map id)
      (hubReplayTapes (fun _ => []) {f with queue := [],seed := []}) = hubReplayTapes (hubReplayFrameBank input) f := by
  subst child
  apply StackIndexEmbedding.tapesAt_map_id
  · intro i
    fin_cases i
    · exact (hubReplayAtHigh _ _ 0).symm
    · exact (hubReplayAtHigh _ _ 1).symm
    · exact (hubReplayAtHigh _ _ 2).symm
    · change input=hubReplayTapes (hubReplayFrameBank input) f (hubReplayLow 460)
      rw [hubReplayAtLow]
      simp [hubReplayFrameBank]
    · exact (hubReplayAtHigh _ _ 3).symm
  · intro p outside
    refine Fin.addCases (motive := fun p => (∀ i,hubReplayFrameSlots i≠p)→
      hubReplayTapes (fun _ => []) {f with queue := [],seed := []} p=hubReplayTapes (hubReplayFrameBank input) f p) ?_ ?_ p outside
    · intro i absent
      have apart : i≠460 := by
        rintro rfl
        exact absent 3 rfl
      simp only [show Fin.castAdd 6 i=hubReplayLow i from rfl,hubReplayAtLow,hubReplayFrameBank,Function.update_of_ne apart]
    · intro i absent
      simp only [show Fin.natAdd 462 i=hubReplayHigh i from rfl,hubReplayAtHigh]
      fin_cases i <;> first | rfl | exact (absent 0 rfl).elim | exact (absent 2 rfl).elim

private def hubReplayBegin {height : ℕ} (f : HubReplayFields) (live : f.queue≠[]) :
    HubReplayRun (hubReplayCfg height (some .next) (fun _ => []) f)
      (hubReplayCfg height (some (.frame HubReplayFrame.main)) (fun _ => []) f) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have atQueue : hubReplayTapes (fun _ => []) f (hubReplayHigh 0)=f.queue := hubReplayAtHigh _ _ 0
  change some (TM2.stepAux (hubReplayProgram height .next) hubReplayInitial (hubReplayTapes (fun _ => []) f))=_
  simp only [hubReplayProgram,TM2.stepAux,atQueue]
  cases shape : f.queue with
  | nil => exact (live shape).elim
  | cons head rest => rfl

private def hubReplayEnd (height : ℕ) (seed left right : HubReplayWord) :
    HubReplayRun (steinerUnaryLateHubReplayStart height [] seed left right)
      (steinerUnaryLateHubReplayHalted height seed left right) 1 := ⟨⟨1,rfl⟩,le_rfl⟩

private noncomputable def hubReplayFrameRun {height n : ℕ} (graph rest : List (HubReplayArc n)) (demand : HubReplayArc n)
    (tape : List Bool) (left right : HubReplayWord) :
    let queue := encodeSteinerUnaryCutRowStream (demand::rest)
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let pending := encodeSteinerUnaryCutRowStream rest
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape []
    HubReplayRun (steinerUnaryLateHubReplayStart height queue seed left right)
      (hubReplayCfg height (some (.copy false)) (hubReplayFrameBank input)
        {queue := pending,seed,incoming := left,outgoing := right})
      (2*seed.length+2*(steinerUnaryOriginalLateDemand demand).length+5) := by
  intro queue seed pending input
  let f : HubReplayFields := {queue,seed,incoming := left,outgoing := right}
  let g : HubReplayFields := {f with queue := pending}
  let first := steinerUnaryLateHubFrameStart queue seed []
  let last := steinerUnaryLateHubFrameHalted pending seed input
  let extra := hubReplayTapes (fun _ => []) {f with queue := [],seed := []}
  let mount := StackIndexEmbedding.mountedReturn hubReplayFrameSlots hubReplayFrameTag (.copy false) extra
  have child := StackIndexEmbedding.mountedReturn_run hubReplayFrameSlots hubReplayFrameTag (.copy false) extra
    (base := HubReplayFrame.m) (host := hubReplayProgram height) (fun _ => rfl)
    (steinerUnaryLateHubFrameMachine_run graph rest demand tape [])
  have enters : mount first=hubReplayCfg height (some (.frame HubReplayFrame.main)) (fun _ => []) f := by
    apply congrArg (fun tapes : HubReplayTapes =>
      (⟨some (.frame HubReplayFrame.main),hubReplayInitial,tapes⟩ : (HubReplayHost height).Cfg))
    rw [← hubReplayFrameBlank]
    exact hubReplayFrameMount f [] first.stk rfl
  have returns : mount last=hubReplayCfg height (some (.copy false)) (hubReplayFrameBank input) g := by
    apply congrArg (fun tapes : HubReplayTapes => (⟨some (.copy false),hubReplayInitial,tapes⟩ : (HubReplayHost height).Cfg))
    exact hubReplayFrameMount g input last.stk rfl
  change HubReplayRun (mount first) (mount last) _ at child
  rw [enters,returns] at child
  have live : f.queue≠[] := by
    change encodeSteinerUnaryCutRowStream (demand::rest)≠[]
    simp only [encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
      List.map_append,List.map_replicate,List.map_cons]
    simp
  have joined := hubReplayThen (hubReplayBegin (height:=height) f live) child
  simpa only [steinerUnaryLateHubReplayStart,f,g,Nat.add_comm 1,Nat.add_assoc] using joined

private def hubReplayHistory (f : HubReplayFields) (outgoing : Bool) : HubReplayWord :=
  if outgoing then f.outgoing else f.incoming

private theorem hubReplayReadHistory (lower : HubReplayLower) (f : HubReplayFields) (outgoing : Bool) :
    hubReplayTapes lower f (hubReplayHigh (hubReplayHistoryPort outgoing))=hubReplayHistory f outgoing := by
  rw [hubReplayAtHigh]
  cases outgoing <;> rfl

private def hubReplayCopyRun {height : ℕ} (lower : HubReplayLower) (f : HubReplayFields) (outgoing : Bool)
    (vacant : lower (hubReplayStepInputPort outgoing)=[]) :
    let word := hubReplayHistory f outgoing
    let after := if outgoing then .step (HubReplayStep 0).main else .copy true
    HubReplayRun (hubReplayCfg height (some (.copy outgoing)) lower f)
      (hubReplayCfg height (some after) (Function.update lower (hubReplayStepInputPort outgoing) word.reverse) f)
      (2*word.length+2) := by
  intro word after
  have run := (hubReplayCopy outgoing).run (host := hubReplayProgram height) rfl rfl word (hubReplayTapes lower f)
    (hubReplayReadHistory lower f outgoing) (hubReplayAtHigh lower f 3)
  change HubReplayRun (hubReplayCfg height (some (.copy outgoing)) lower f)
    (⟨some after,hubReplayInitial,Function.update (hubReplayTapes lower f) (hubReplayLow (hubReplayStepInputPort outgoing))
      (word.reverse++hubReplayTapes lower f (hubReplayLow (hubReplayStepInputPort outgoing)))⟩ : (HubReplayHost height).Cfg) _ at run
  simpa only [hubReplayAtLow,vacant,List.append_nil,hubReplaySetLow,hubReplayCfg] using run

private def hubReplayCollectRun {height : ℕ} (lower : HubReplayLower) (f : HubReplayFields) (outgoing : Bool)
    (word : HubReplayWord) (output : lower (hubReplayStepOutputPort outgoing)=word) :
    let recorded := word.reverse++hubReplayHistory f outgoing
    let after := if outgoing then .drain else .collect true
    HubReplayRun (hubReplayCfg height (some (.collect outgoing)) lower f)
      (hubReplayCfg height (some after) (Function.update lower (hubReplayStepOutputPort outgoing) [])
        (hubReplayUpdateHistory f outgoing recorded)) (word.length+1) := by
  intro recorded after
  have live : hubReplayTapes lower f (hubReplayLow (hubReplayStepOutputPort outgoing))=word :=
    (hubReplayAtLow _ _ _).trans output
  have run := (hubReplayCollect outgoing).runAll (host := hubReplayProgram height) rfl word (hubReplayTapes lower f) live rfl
  change HubReplayRun (hubReplayCfg height (some (.collect outgoing)) lower f)
    (⟨some after,hubReplayInitial,Function.update (Function.update (hubReplayTapes lower f)
      (hubReplayHigh (hubReplayHistoryPort outgoing)) ([]++word.reverse++hubReplayTapes lower f
        (hubReplayHigh (hubReplayHistoryPort outgoing)))) (hubReplayLow (hubReplayStepOutputPort outgoing)) []⟩ :
        (HubReplayHost height).Cfg) _ at run
  simpa only [List.nil_append,hubReplayReadHistory,hubReplaySetHistory,hubReplaySetLow,hubReplayCfg,recorded] using run

set_option maxRecDepth 4096 in
private theorem hubReplayInstallLegs (height : ℕ) (input left right : HubReplayWord) :
    Function.update (Function.update (hubReplayFrameBank input) 63 left) 236 right=
      (steinerUnaryOriginalLateHubStepStart height input left right []).stk := by
  rw [steinerUnaryOriginalLateHubStepStart_stk]
  funext i
  by_cases incoming : i=63
  · subst i
    rfl
  by_cases outgoing : i=236
  · subst i
    rfl
  by_cases frame : i=460
  · subst i
    rfl
  by_cases tail : i=52
  · subst i
    rfl
  simp only [Function.update_of_ne incoming,Function.update_of_ne outgoing,Function.update_of_ne frame,
    tail,incoming,outgoing,frame,hubReplayFrameBank,ite_false]

private noncomputable def hubReplayStepRun {height n : ℕ} (graph left right : List (HubReplayArc n))
    (demand : HubReplayArc n) (tape : List Bool) (f : HubReplayFields) :
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape []
    let incoming := encodeSteinerUnaryCutRowStream left
    let outgoing := encodeSteinerUnaryCutRowStream right
    let first := steinerUnaryOriginalLateHubStepStart height input incoming outgoing []
    let last := steinerUnaryOriginalLateHubStepFinal height graph left right demand tape [] []
    HubReplayRun (hubReplayCfg height (some (.step (HubReplayStep height).main)) first.stk f)
      (hubReplayCfg height (some (.collect false)) last.stk f)
      ((steinerUnaryOriginalLateHubStepClock height).eval (input.length+incoming.length+outgoing.length)) := by
  intro input incoming outgoing first last
  let extra := hubReplayTapes (fun _ => []) f
  let mount := StackIndexEmbedding.mountedReturn hubReplayLow hubReplayStepTag (.collect false) extra
  have child := StackIndexEmbedding.mountedReturn_run hubReplayLow hubReplayStepTag (.collect false) extra
    (base := (HubReplayStep height).m) (host := hubReplayProgram height) (fun _ => rfl)
    (steinerUnaryOriginalLateHubStepMachine_run height graph left right demand tape [] [])
  have enters : mount first=hubReplayCfg height (some (.step (HubReplayStep height).main)) first.stk f := by
    apply congrArg (fun tapes : HubReplayTapes =>
      (⟨some (.step (HubReplayStep height).main),hubReplayInitial,tapes⟩ : (HubReplayHost height).Cfg))
    exact hubReplayMountLow first.stk f
  have returns : mount last=hubReplayCfg height (some (.collect false)) last.stk f := by
    apply congrArg (fun tapes : HubReplayTapes => (⟨some (.collect false),hubReplayInitial,tapes⟩ : (HubReplayHost height).Cfg))
    exact hubReplayMountLow last.stk f
  change HubReplayRun (mount first) (mount last) _ at child
  rw [enters,returns] at child
  exact child

private noncomputable def hubReplayReset {height : ℕ} (lower : HubReplayLower) (f : HubReplayFields) :
    HubReplayRun (hubReplayCfg height (some .drain) lower f)
      (hubReplayCfg height (some .next) (fun _ => []) f) (StackTapeDrain.mass lower+2) := by
  let mark : HubReplayWord := [steinerGraphSeedEarlyDivider]
  let lowMark : HubReplayLower := Function.update (fun _ => []) 460 mark
  let first : TM2.Cfg (fun _ : Fin 462 => HubReplaySymbol) Unit HubReplayRegister := ⟨some (),hubReplayInitial,lower⟩
  let last : TM2.Cfg (fun _ : Fin 462 => HubReplaySymbol) Unit HubReplayRegister := ⟨none,hubReplayInitial,lowMark⟩
  let extra := hubReplayTapes (fun _ => []) f
  let mount := StackIndexEmbedding.mountedReturn hubReplayLow hubReplayDrainTag .clean extra
  have child := StackIndexEmbedding.mountedReturn_run hubReplayLow hubReplayDrainTag .clean extra
    (base := fun _ => hubReplayDrain.code) (host := hubReplayProgram height) (fun _ => rfl)
    (hubReplayDrain.run (host := fun _ => hubReplayDrain.code) rfl lower)
  have enters : mount first=hubReplayCfg height (some .drain) lower f := by
    apply congrArg (fun tapes : HubReplayTapes => (⟨some .drain,hubReplayInitial,tapes⟩ : (HubReplayHost height).Cfg))
    exact hubReplayMountLow lower f
  have returns : mount last=hubReplayCfg height (some .clean) lowMark f := by
    apply congrArg (fun tapes : HubReplayTapes => (⟨some .clean,hubReplayInitial,tapes⟩ : (HubReplayHost height).Cfg))
    exact hubReplayMountLow lowMark f
  change HubReplayRun (mount first) (mount last) (StackTapeDrain.mass lower+1) at child
  rw [enters,returns] at child
  have clean : HubReplayRun (hubReplayCfg height (some .clean) lowMark f)
      (hubReplayCfg height (some .next) (fun _ => []) f) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some .next,hubReplayInitial,Function.update (hubReplayTapes lowMark f) (hubReplayLow 460)
      ((hubReplayTapes lowMark f (hubReplayLow 460)).tail)⟩ : (HubReplayHost height).Cfg)=_
    rw [hubReplayAtLow,show lowMark 460=mark from Function.update_self _ _ _,hubReplaySetLow]
    have blank : Function.update lowMark 460 []=(fun _ => []) := by
      change Function.update (Function.update (fun _ : Fin 462 => []) 460 mark) 460 []=_
      rw [Function.update_idem]
      exact Function.update_eq_self ..
    rw [show mark.tail=[] from rfl,blank]
    rfl
  simpa only [Nat.add_assoc] using hubReplayThen child clean

private theorem hubReplayRowsAppend {n : ℕ} (a b : List (HubReplayArc n)) :
    encodeSteinerUnaryCutRowStream (a++b)=encodeSteinerUnaryCutRowStream a++encodeSteinerUnaryCutRowStream b := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]

private theorem hubReplayRowsLength {n : ℕ} (rows : List (HubReplayArc n)) :
    (encodeSteinerUnaryCutRowStream rows).length≤2*n*rows.length := by
  unfold encodeSteinerUnaryCutRowStream
  simp only [List.length_map]
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons edge rest smaller =>
    rw [List.map_cons,show steinerUnaryArcValues edge=(edge.1.val,edge.2.val) from rfl,encodeSteinerUnaryArcRows_cons]
    simp only [List.length_append,List.length_cons,List.length_replicate,Nat.mul_succ]
    have left := edge.1.isLt
    have right := edge.2.isLt
    omega

private theorem hubReplayAdmissionCount {n : ℕ} (demand : HubReplayArc n) (route : Option (SteinerLateIntervalRoute n))
    (covered : Bool) :
    let rows := steinerUnaryLateHubAdmittedRows demand route covered
    rows.1.length≤1 ∧ rows.2.length≤1 := by
  cases covered with
  | true => simp [steinerUnaryLateHubAdmittedRows]
  | false =>
    cases route with
    | none => simp [steinerUnaryLateHubAdmittedRows,steinerUnaryLateHubLegRows]
    | some route => cases route <;> simp [steinerUnaryLateHubAdmittedRows,steinerUnaryLateHubLegRows]

private theorem hubReplayAdditionsLength {n : ℕ} (graph left right : List (HubReplayArc n))
    (d : HubReplayArc n) (route : Option (SteinerLateIntervalRoute n)) :
    let added := steinerUnaryLateHubStepRows graph left right d route
    (encodeSteinerUnaryCutRowStream added.1).length+(encodeSteinerUnaryCutRowStream added.2).length≤4*n := by
  intro added
  have count : added.1.length≤1 ∧ added.2.length≤1 := hubReplayAdmissionCount d route _
  have leftSize := (hubReplayRowsLength added.1).trans (Nat.mul_le_mul_left (2*n) count.1)
  have rightSize := (hubReplayRowsLength added.2).trans (Nat.mul_le_mul_left (2*n) count.2)
  omega

private theorem hubReplayOriginalFrameLength {n : ℕ} (graph : List (HubReplayArc n)) (d : HubReplayArc n)
    (tape : List Bool) :
    (encodeSteinerUnaryOriginalLateDecision graph d tape []).length=
      (steinerUnaryLateHubSeedPrefix graph tape).length+(steinerUnaryOriginalLateDemand d).length+1 := by
  simp only [steinerUnaryLateHubSeedPrefix,encodeSteinerUnaryOriginalLateDecision,List.length_append,List.length_reverse,
    List.length_cons,List.length_nil]
  omega

private theorem hubReplayPolynomialMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private noncomputable def hubReplayRoundInput : Polynomial ℕ :=
  Polynomial.C 4*Polynomial.X^2+Polynomial.C 2*Polynomial.X+Polynomial.C 1

private noncomputable def hubReplayRoundClock (height : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let buys := (steinerUnaryOriginalLateHubStepClock height).comp hubReplayRoundInput
  buys+Polynomial.C 462*(hubReplayRoundInput+Polynomial.C (steinerFinTM2PushBound (HubReplayStep height))*buys)+
    Polynomial.C 8*X^2+Polynomial.C 8*X+Polynomial.C 13

private theorem hubReplayReturnedBankLength {height n : ℕ} (graph left right : List (HubReplayArc n))
    (d : HubReplayArc n) (tape : List Bool) (bound : ℕ)
    (fits : (encodeSteinerUnaryOriginalLateDecision graph d tape []).length+
      (encodeSteinerUnaryCutRowStream left).length+(encodeSteinerUnaryCutRowStream right).length≤bound) :
    let child := steinerUnaryOriginalLateHubStepFinal height graph left right d tape [] []
    let lower := Function.update (Function.update child.stk 398 []) 399 []
    StackTapeDrain.mass lower ≤ 462*(bound+steinerFinTM2PushBound (HubReplayStep height)*
      (steinerUnaryOriginalLateHubStepClock height).eval bound) := by
  intro child lower
  let input := encodeSteinerUnaryOriginalLateDecision graph d tape []
  let a := encodeSteinerUnaryCutRowStream left
  let b := encodeSteinerUnaryCutRowStream right
  let start := steinerUnaryOriginalLateHubStepStart height input a b []
  let clk := steinerUnaryOriginalLateHubStepClock height
  have run : EvalsToInTime (HubReplayStep height).step start (some child) (clk.eval (input.length+a.length+b.length)) :=
    steinerUnaryOriginalLateHubStepMachine_run height graph left right d tape [] []
  have bounded (port : Fin 462) : (lower port).length≤bound+steinerFinTM2PushBound (HubReplayStep height)*clk.eval bound := by
    have emptyOnly : (lower port).length≤(child.stk port).length := by
      change (Function.update (Function.update child.stk 398 []) 399 [] port).length≤_
      by_cases atLeft : port=398
      · subst port
        exact Nat.zero_le _
      by_cases atRight : port=399
      · subst port
        exact Nat.zero_le _
      simp only [Function.update_of_ne atLeft,Function.update_of_ne atRight,le_refl]
    have before : (start.stk port).length≤bound := by
      change ((steinerUnaryOriginalLateHubStepStart height input a b []).stk port).length≤bound
      rw [steinerUnaryOriginalLateHubStepStart_stk]
      change (if port=52 then [] else if port=63 then a else if port=236 then b else if port=460 then input else []).length≤bound
      change input.length+a.length+b.length≤bound at fits
      split <;> (try split) <;> (try split) <;> (try split) <;> (try simp only [List.length_nil]) <;> omega
    have later : clk.eval (input.length+a.length+b.length)≤clk.eval bound := hubReplayPolynomialMono clk fits
    exact emptyOnly.trans ((steinerFinTM2FrameLength_le (HubReplayStep height) run port).trans
      (Nat.add_le_add before (Nat.mul_le_mul_left _ later)))
  calc
    StackTapeDrain.mass lower ≤ ∑ _ : Fin 462, (bound+steinerFinTM2PushBound (HubReplayStep height)*clk.eval bound) :=
      Finset.sum_le_sum fun port _ => bounded port
    _ = _ := by simp [clk,Nat.mul_comm]

set_option maxRecDepth 4096 in
private noncomputable def hubReplayRoundRun {height n : ℕ} (graph : List (HubReplayArc n))
    (tape : List Bool) (history : HubReplayRows n) (d : HubReplayArc n) (rest : List (HubReplayArc n)) (size : ℕ)
    (vertices : n≤size) (fixedFits : (steinerUnaryLateHubSeedPrefix graph tape).length+(steinerUnaryOriginalLateDemand d).length≤size)
    (historyFits : (encodeSteinerUnaryCutRowStream history.1).length+(encodeSteinerUnaryCutRowStream history.2).length≤size+4*size^2) :
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let after := steinerUnaryLateHubReplayStep height graph tape history d
    HubReplayRun (steinerUnaryLateHubReplayStart height (encodeSteinerUnaryCutRowStream (d::rest)) seed
      (encodeSteinerUnaryCutRowStream history.1).reverse (encodeSteinerUnaryCutRowStream history.2).reverse)
      (steinerUnaryLateHubReplayStart height (encodeSteinerUnaryCutRowStream rest) seed
        (encodeSteinerUnaryCutRowStream after.1).reverse (encodeSteinerUnaryCutRowStream after.2).reverse)
      ((hubReplayRoundClock height).eval size) := by
  intro seed after
  let input := encodeSteinerUnaryOriginalLateDecision graph d tape []
  let left := encodeSteinerUnaryCutRowStream history.1
  let right := encodeSteinerUnaryCutRowStream history.2
  let next := encodeSteinerUnaryCutRowStream rest
  let f : HubReplayFields := {queue := next,seed,incoming := left.reverse,outgoing := right.reverse}
  let before := hubReplayFrameBank input
  let oneLeg := Function.update before 63 left
  let bothLegs := Function.update oneLeg 236 right
  have framed := hubReplayFrameRun (height:=height) graph rest d tape left.reverse right.reverse
  have firstEmpty : before 63=[] := by
    change Function.update (fun _ : Fin 462 => ([] : HubReplayWord)) 460 input 63=[]
    rw [Function.update_of_ne (show (63 : Fin 462)≠460 by decide)]
  have secondEmpty : oneLeg 236=[] := by
    change Function.update before 63 left 236=[]
    rw [Function.update_of_ne (show (236 : Fin 462)≠63 by decide)]
    change Function.update (fun _ : Fin 462 => ([] : HubReplayWord)) 460 input 236=[]
    rw [Function.update_of_ne (show (236 : Fin 462)≠460 by decide)]
  have copiedLeft := hubReplayCopyRun (height:=height) before f false firstEmpty
  have copiedRight := hubReplayCopyRun (height:=height) oneLeg f true secondEmpty
  change HubReplayRun (hubReplayCfg height (some (.copy false)) before f)
    (hubReplayCfg height (some (.copy true)) (Function.update before 63 left.reverse.reverse) f)
    (2*left.reverse.length+2) at copiedLeft
  change HubReplayRun (hubReplayCfg height (some (.copy true)) oneLeg f)
    (hubReplayCfg height (some (.step (HubReplayStep height).main)) (Function.update oneLeg 236 right.reverse.reverse) f)
    (2*right.reverse.length+2) at copiedRight
  rw [List.reverse_reverse,List.length_reverse] at copiedLeft copiedRight
  have install : bothLegs=(steinerUnaryOriginalLateHubStepStart height input left right []).stk :=
    hubReplayInstallLegs height input left right
  rw [show Function.update oneLeg 236 right=bothLegs from rfl,install] at copiedRight
  have purchase := hubReplayStepRun (height:=height) graph history.1 history.2 d tape f
  let final := steinerUnaryOriginalLateHubStepFinal height graph history.1 history.2 d tape [] []
  let route := steinerUnaryOriginalLateDecisionAnswer height graph d tape
  let legs := steinerUnaryLateHubStepRows graph history.1 history.2 d route
  let addLeft := encodeSteinerUnaryCutRowStream legs.1
  let addRight := encodeSteinerUnaryCutRowStream legs.2
  have output := steinerUnaryOriginalLateHubStepFinal_legs height graph history.1 history.2 d tape [] []
  have collectLeft := hubReplayCollectRun (height:=height) final.stk f false addLeft output.1
  let lower := Function.update final.stk 398 []
  let g : HubReplayFields := {f with incoming := addLeft.reverse++left.reverse}
  let finished := Function.update lower 399 []
  let h : HubReplayFields := {g with outgoing := addRight.reverse++right.reverse}
  have rightLive : lower 399=addRight := by
    change Function.update final.stk 398 [] 399=addRight
    rw [Function.update_of_ne (show (399 : Fin 462)≠398 by decide)]
    exact output.2
  have collectRight := hubReplayCollectRun (height:=height) lower g true addRight rightLive
  have drain := hubReplayReset (height:=height) finished h
  have already := hubReplayThen (hubReplayThen framed copiedLeft) copiedRight
  have added := hubReplayThen (hubReplayThen (hubReplayThen already purchase) collectLeft) collectRight
  have run := hubReplayThen added drain
  have leftBytes : (encodeSteinerUnaryCutRowStream after.1).reverse=addLeft.reverse++left.reverse := by
    change (encodeSteinerUnaryCutRowStream (history.1++legs.1)).reverse=_
    rw [hubReplayRowsAppend,List.reverse_append]
  have rightBytes : (encodeSteinerUnaryCutRowStream after.2).reverse=addRight.reverse++right.reverse := by
    change (encodeSteinerUnaryCutRowStream (history.2++legs.2)).reverse=_
    rw [hubReplayRowsAppend,List.reverse_append]
  rw [leftBytes,rightBytes]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have inputShape : input.length=seed.length+(steinerUnaryOriginalLateDemand d).length+1 := hubReplayOriginalFrameLength graph d tape
  have sizeShape : hubReplayRoundInput.eval size=4*size^2+2*size+1 := by
    simp only [hubReplayRoundInput,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  change seed.length+(steinerUnaryOriginalLateDemand d).length≤size at fixedFits
  change left.length+right.length≤size+4*size^2 at historyFits
  have fits : input.length+left.length+right.length≤hubReplayRoundInput.eval size := by
    rw [sizeShape]
    omega
  have childTicks : (steinerUnaryOriginalLateHubStepClock height).eval (input.length+left.length+right.length)≤
      (steinerUnaryOriginalLateHubStepClock height).eval (hubReplayRoundInput.eval size) :=
    hubReplayPolynomialMono (steinerUnaryOriginalLateHubStepClock height) fits
  have drainTicks := hubReplayReturnedBankLength (height:=height) graph history.1 history.2 d tape
    (hubReplayRoundInput.eval size) fits
  have collectTicks : addLeft.length+addRight.length≤4*n := hubReplayAdditionsLength graph history.1 history.2 d route
  change (2*seed.length+2*(steinerUnaryOriginalLateDemand d).length+5)+(2*left.length+2)+(2*right.length+2)+
    (steinerUnaryOriginalLateHubStepClock height).eval (input.length+left.length+right.length)+(addLeft.length+1)+
    (addRight.length+1)+(StackTapeDrain.mass finished+2)≤_
  change StackTapeDrain.mass finished≤_ at drainTicks
  simp only [hubReplayRoundClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
    Polynomial.eval_pow,Polynomial.eval_X]
  omega

private theorem hubReplayHistoryGrowth {height n : ℕ} (graph : List (HubReplayArc n)) (tape : List Bool)
    (history : HubReplayRows n) (demand : HubReplayArc n) :
    let next := steinerUnaryLateHubReplayStep height graph tape history demand
    (encodeSteinerUnaryCutRowStream next.1).length+(encodeSteinerUnaryCutRowStream next.2).length≤
      (encodeSteinerUnaryCutRowStream history.1).length+(encodeSteinerUnaryCutRowStream history.2).length+4*n := by
  intro next
  let route := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
  let legs := steinerUnaryLateHubStepRows graph history.1 history.2 demand route
  change (encodeSteinerUnaryCutRowStream (history.1++legs.1)).length+
    (encodeSteinerUnaryCutRowStream (history.2++legs.2)).length≤_
  rw [hubReplayRowsAppend,hubReplayRowsAppend,List.length_append,List.length_append]
  have size := hubReplayAdditionsLength graph history.1 history.2 demand route
  change (encodeSteinerUnaryCutRowStream legs.1).length+(encodeSteinerUnaryCutRowStream legs.2).length≤4*n at size
  omega

/-- Each revealed request adds at most one unary leg to each saved history. -/
theorem steinerUnaryLateHubReplayRows_encoded_length_le {n : ℕ} (height : ℕ) (graph : List (HubReplayArc n)) (tape : List Bool)
    (history : HubReplayRows n) (requests : List (HubReplayArc n)) :
    let ending := steinerUnaryLateHubReplayRows height graph tape history requests
    (encodeSteinerUnaryCutRowStream ending.1).length+(encodeSteinerUnaryCutRowStream ending.2).length≤
      (encodeSteinerUnaryCutRowStream history.1).length+(encodeSteinerUnaryCutRowStream history.2).length+4*n*requests.length := by
  induction requests generalizing history with
  | nil => simp [steinerUnaryLateHubReplayRows]
  | cons demand rest ih =>
    intro ending
    let next := steinerUnaryLateHubReplayStep height graph tape history demand
    have stepSize := hubReplayHistoryGrowth (height:=height) graph tape history demand
    have restSize : (encodeSteinerUnaryCutRowStream ending.1).length+(encodeSteinerUnaryCutRowStream ending.2).length≤
        (encodeSteinerUnaryCutRowStream next.1).length+(encodeSteinerUnaryCutRowStream next.2).length+4*n*rest.length := ih next
    change (encodeSteinerUnaryCutRowStream next.1).length+(encodeSteinerUnaryCutRowStream next.2).length≤_ at stepSize
    simp only [List.length_cons,Nat.mul_succ]
    omega

private theorem hubReplaySeedWidth {n : ℕ} (graph : List (HubReplayArc n)) (tape : List Bool) :
    n≤(steinerUnaryLateHubSeedPrefix graph tape).length := by
  have framed := steinerUnarySccConnectorGraphWord_length graph
  change (steinerUnaryOriginalLateGraph graph).length=n+1+(encodeSteinerUnaryCutRowStream graph).length at framed
  simp only [steinerUnaryLateHubSeedPrefix,encodeSteinerUnaryGraphSeedStart,encodeSteinerUnaryGraphSeedDecoder,
    List.length_reverse,List.length_append,List.length_cons,List.length_nil,List.length_map]
  change n≤(encodeSteinerUnaryGraphHopCodes graph).length+(_+_)+_
  have dim : (encodeSteinerUnaryGraphHopCodes graph).length=(steinerUnaryOriginalLateGraph graph).length := by
    simp only [steinerUnaryOriginalLateGraph,List.length_map]
  omega

set_option maxRecDepth 4096 in
private noncomputable def hubReplayRunFrom {height n : ℕ} (graph : List (HubReplayArc n)) (tape : List Bool)
    (size : ℕ) (vertices : n≤size) (history : HubReplayRows n) (done : ℕ) (requests : List (HubReplayArc n))
    (historyFits : (encodeSteinerUnaryCutRowStream history.1).length+(encodeSteinerUnaryCutRowStream history.2).length≤size+4*n*done)
    (countFits : done+requests.length≤size)
    (queueFits : (steinerUnaryLateHubSeedPrefix graph tape).length+(encodeSteinerUnaryCutRowStream requests).length≤size) :
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let result := steinerUnaryLateHubReplayRows height graph tape history requests
    HubReplayRun (steinerUnaryLateHubReplayStart height (encodeSteinerUnaryCutRowStream requests) seed
      (encodeSteinerUnaryCutRowStream history.1).reverse (encodeSteinerUnaryCutRowStream history.2).reverse)
      (steinerUnaryLateHubReplayHalted height seed (encodeSteinerUnaryCutRowStream result.1).reverse
        (encodeSteinerUnaryCutRowStream result.2).reverse)
      (requests.length*(hubReplayRoundClock height).eval size+1) := by
  induction requests generalizing history done with
  | nil =>
    intro seed result
    change HubReplayRun (steinerUnaryLateHubReplayStart height [] seed (encodeSteinerUnaryCutRowStream history.1).reverse
      (encodeSteinerUnaryCutRowStream history.2).reverse) (steinerUnaryLateHubReplayHalted height seed
      (encodeSteinerUnaryCutRowStream history.1).reverse (encodeSteinerUnaryCutRowStream history.2).reverse) (0*(hubReplayRoundClock height).eval size+1)
    rw [Nat.zero_mul,Nat.zero_add]
    exact hubReplayEnd height seed (encodeSteinerUnaryCutRowStream history.1).reverse (encodeSteinerUnaryCutRowStream history.2).reverse
  | cons demand rest ih =>
    intro seed result
    let next := steinerUnaryLateHubReplayStep height graph tape history demand
    have doneFits : done≤size := by omega
    have square : 4*n*done≤4*size^2 := by
      calc
        _ ≤ (4*size)*size := Nat.mul_le_mul (Nat.mul_le_mul_left 4 vertices) doneFits
        _ = _ := by simp only [pow_two,Nat.mul_assoc]
    have fixed : (steinerUnaryLateHubSeedPrefix graph tape).length+(steinerUnaryOriginalLateDemand demand).length+
        (encodeSteinerUnaryCutRowStream rest).length≤size := by
      have bytes : encodeSteinerUnaryCutRowStream (demand::rest)=
          steinerUnaryOriginalLateDemand demand++encodeSteinerUnaryCutRowStream rest := by
        rw [show demand::rest=[demand]++rest from rfl,hubReplayRowsAppend,steinerUnaryOriginalLateDemand_bare]
      rw [bytes,List.length_append] at queueFits
      exact (Nat.add_assoc ..).symm ▸ queueFits
    have step := hubReplayRoundRun (height:=height) graph tape history demand rest size vertices (by omega) (by omega)
    have growth := hubReplayHistoryGrowth (height:=height) graph tape history demand
    have nextHistory : (encodeSteinerUnaryCutRowStream next.1).length+(encodeSteinerUnaryCutRowStream next.2).length≤
        size+4*n*(done+1) := by
      rw [Nat.mul_succ]
      exact growth.trans (by omega)
    have more := ih next (done+1) nextHistory (by simp only [List.length_cons] at countFits; omega) (by omega)
    have run := hubReplayThen step more
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The whole late replay uses a polynomial number of transitions in the framed input length. -/
noncomputable def steinerUnaryLateHubReplayClock (height : ℕ) : Polynomial ℕ :=
  Polynomial.X*hubReplayRoundClock height+Polynomial.C 1

set_option maxRecDepth 4096 in
/-- Exact late hub history replay from the original graph, finite seed, and ordered request suffix. -/
noncomputable def steinerUnaryLateHubReplayMachine_run {n : ℕ} (height : ℕ) (graph : List (HubReplayArc n))
    (tape : List Bool) (history : HubReplayRows n) (requests : List (HubReplayArc n)) :
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let left := encodeSteinerUnaryCutRowStream history.1
    let right := encodeSteinerUnaryCutRowStream history.2
    let pending := encodeSteinerUnaryCutRowStream requests
    let result := steinerUnaryLateHubReplayRows height graph tape history requests
    let size := seed.length+left.length+right.length+pending.length
    HubReplayRun (steinerUnaryLateHubReplayStart height pending seed left.reverse right.reverse)
      (steinerUnaryLateHubReplayHalted height seed (encodeSteinerUnaryCutRowStream result.1).reverse
        (encodeSteinerUnaryCutRowStream result.2).reverse)
      ((steinerUnaryLateHubReplayClock height).eval size) := by
  intro seed left right pending result size
  have dim : n≤seed.length := hubReplaySeedWidth graph tape
  have vertices : n≤size := dim.trans (by dsimp only [size]; omega)
  have count : requests.length≤pending.length := by
    simpa only [pending,encodeSteinerUnaryCutRowStream,List.length_map] using
      steinerUnaryArcRows_count_le_frame (requests.map steinerUnaryArcValues)
  have countFits : 0+requests.length≤size := by dsimp only [size]; omega
  have frameFits : seed.length+pending.length≤size := by dsimp only [size]; omega
  have histFits : left.length+right.length≤size+4*n*0 := by dsimp only [size]; omega
  have run := hubReplayRunFrom (height:=height) graph tape size vertices history 0 requests histFits countFits frameFits
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryLateHubReplayClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simpa only [Nat.zero_add] using countFits)) _

/-- After successful finite-tape decoding, the native history is exactly the Section 5 history for every late prefix. -/
theorem steinerUnaryLateHubReplayRows_phase {n : ℕ} (height : ℕ) (graph : List (HubReplayArc n)) (tape : List Bool)
    (early : EarlySteinerRule graph.toFinset) (limit : ℕ) (history : SteinerPhaseTraces (Fin n))
    (requests : List (HubReplayArc n))
    {fields : SteinerSeedFieldLists ((forestScale graph.toFinset height).log2+1) (Fintype.card (Fin n)) graph.toFinset.card}
    (adequate : steinerBitBudget graph.toFinset height≤tape.length)
    (decoded : steinerGraphSeedFieldsOfTape height graph (tape.take (steinerBitBudget graph.toFinset height))=some fields)
    (afterEarly : limit≤history.early.length) :
    let draws := fields.2.1.map (fun row => ((steinerVertexIndex (Fin n)).symm row.1,row.2))
    let hubs := (draws.map Prod.fst).toFinset
    steinerUnaryLateHubReplayRows height graph tape (steinerLateHubLegHistory graph.toFinset hubs history.hits) requests =
      steinerLateHubLegHistory graph.toFinset hubs (requests.foldl (steinerPhaseStep early limit hubs) history).hits := by
  intro draws hubs
  have mode (d : HubReplayArc n) : steinerUnaryOriginalLateDecisionAnswer height graph d tape =
      some (steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval graph.toFinset d).card (hitHub graph.toFinset hubs d)) := by
    unfold steinerUnaryOriginalLateDecisionAnswer
    dsimp only
    rw [ite_eq_right (Nat.not_lt.mpr adequate),decoded]
    rfl
  have one (legs : HubReplayRows n) (d : HubReplayArc n) :
      steinerUnaryLateHubReplayStep height graph tape legs d=steinerLateHubLegStep graph hubs legs d := by
    unfold steinerUnaryLateHubReplayStep
    dsimp only
    rw [mode]
    rfl
  have replay (legs : HubReplayRows n) (remaining : List (HubReplayArc n)) :
      steinerUnaryLateHubReplayRows height graph tape legs remaining=steinerLateHubLegReplay graph hubs legs remaining := by
    induction remaining generalizing legs with
    | nil => rfl
    | cons demand rest ih =>
      change steinerUnaryLateHubReplayRows height graph tape (steinerUnaryLateHubReplayStep height graph tape legs demand) rest =
        steinerLateHubLegReplay graph hubs (steinerLateHubLegStep graph hubs legs demand) rest
      rw [one]
      exact ih _
  rw [replay]
  exact steinerLateHubLegReplay_phase graph early limit hubs history requests afterEarly

end OnlineReachabilityPreservers
