import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinInsertionMachine
import OnlineReachabilityPreservers.SteinerUnaryLateHubFrameMachine
import OnlineReachabilityPreservers.SteinerStackDrain
import OnlineReachabilityPreservers.SteinerStackOutputSize

/-! Replay the exact thin-admission history using one saved original graph and finite tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinOnlineArc (n : ℕ) := Fin n × Fin n
private abbrev ThinOnlineSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinOnlineWord := List ThinOnlineSymbol
private abbrev ThinOnlineFrame := steinerUnaryLateHubFrameMachine
private abbrev ThinOnlineStep (h : ℕ) := steinerUnaryOriginalLateThinInsertionMachine h
private abbrev ThinOnlinePorts := Fin (66+(12+4))
private abbrev ThinOnlineTapes := ThinOnlinePorts → ThinOnlineWord
private abbrev ThinOnlineDecision := Fin 66 → ThinOnlineWord

private instance : Fintype ThinOnlineSymbol := (ThinOnlineStep 0).Γk₀Fin
private instance : Fintype ThinOnlineFrame.Λ := ThinOnlineFrame.ΛFin
private instance : Fintype (ThinOnlineStep 0).Λ := (ThinOnlineStep 0).ΛFin
private instance : Fintype (ThinOnlineStep 0).σ := (ThinOnlineStep 0).σFin

private inductive ThinOnlineLabel where
  | next
  | frame (state : ThinOnlineFrame.Λ)
  | insert (state : (ThinOnlineStep 0).Λ)
  | drain | clean
  deriving Fintype

private abbrev ThinOnlineRegister := Option ThinOnlineSymbol × (ThinOnlineStep 0).σ
private abbrev ThinOnlineCode := StackMachineTag.Program ThinOnlinePorts ThinOnlineSymbol ThinOnlineLabel ThinOnlineRegister
private def thinOnlineInitial : ThinOnlineRegister := (none,(ThinOnlineStep 0).initialState)
private def thinOnlineRecord (seen : Option ThinOnlineSymbol) : ThinOnlineRegister := (seen,thinOnlineInitial.2)
private def thinOnlineLow : Fin 66 ↪ ThinOnlinePorts := Fin.castAddEmb (12+4)
private def thinOnlineHigh : Fin 16 ↪ ThinOnlinePorts := Fin.natAddEmb 66
private def thinOnlineStepSlots : Fin 78 ↪ ThinOnlinePorts := Fin.castAddEmb 4
private def thinOnlineFrameSlots : Fin 5 ↪ ThinOnlinePorts where
  toFun := ![thinOnlineHigh 12,thinOnlineHigh 13,thinOnlineHigh 14,thinOnlineLow 56,thinOnlineHigh 15]
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide

private def thinOnlineFrameTag : StackMachineTag ThinOnlineSymbol ThinOnlineSymbol
    ThinOnlineFrame.Λ ThinOnlineLabel ThinOnlineFrame.σ ThinOnlineRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := thinOnlineRecord
  readRegister := Prod.fst
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinOnlineStepTag : StackMachineTag ThinOnlineSymbol ThinOnlineSymbol
    (ThinOnlineStep 0).Λ ThinOnlineLabel (ThinOnlineStep 0).σ ThinOnlineRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .insert
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinOnlineDrainTag : StackMachineTag ThinOnlineSymbol ThinOnlineSymbol Unit ThinOnlineLabel
    ThinOnlineRegister ThinOnlineRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel _ := .drain
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinOnlineDrain : StackTapeDrain (Fin 66) ThinOnlineSymbol Unit ThinOnlineRegister where
  ports := List.finRange 66
  complete := List.mem_finRange
  output := 56
  mark := steinerGraphSeedEarlyDivider
  again := ()
  initial := thinOnlineInitial
  record := thinOnlineRecord
  read := Prod.fst
  read_record _ := rfl

private def thinOnlineProgram (height : ℕ) : ThinOnlineLabel → ThinOnlineCode
  | .next => peek (thinOnlineHigh 12) (fun _ seen => thinOnlineRecord seen) <|
      branch (fun r => r.1.isSome)
        (load (fun _ => thinOnlineInitial) (goto fun _ => .frame ThinOnlineFrame.main))
        (load (fun _ => thinOnlineInitial) halt)
  | .frame state => StackIndexEmbedding.statement thinOnlineFrameSlots <|
      thinOnlineFrameTag.returningStatement (.insert (ThinOnlineStep height).main) (ThinOnlineFrame.m state)
  | .insert state => StackIndexEmbedding.statement thinOnlineStepSlots <|
      thinOnlineStepTag.returningStatement .drain ((ThinOnlineStep height).m state)
  | .drain => StackIndexEmbedding.statement thinOnlineLow <| thinOnlineDrainTag.returningStatement .clean thinOnlineDrain.code
  | .clean => pop (thinOnlineLow 56) (fun _ _ => thinOnlineInitial) (goto fun _ => .next)

/-- Keep one reversed history of first thin admissions while reading the original requests in order. -/
abbrev steinerUnaryLateThinReplayMachine (height : ℕ) : FinTM2 where
  K := ThinOnlinePorts
  k₀ := thinOnlineHigh 12
  k₁ := thinOnlineHigh 7
  Γ _ := ThinOnlineSymbol
  Λ := ThinOnlineLabel
  σ := ThinOnlineRegister
  main := .next
  initialState := thinOnlineInitial
  m := thinOnlineProgram height

private abbrev ThinOnlineHost := steinerUnaryLateThinReplayMachine
private structure ThinOnlineFields where
  seen : ThinOnlineWord
  queue : ThinOnlineWord
  seed : ThinOnlineWord
private def thinOnlineFields (f : ThinOnlineFields) (p : Fin 16) : ThinOnlineWord :=
  if p=7 then f.seen else if p=12 then f.queue else if p=14 then f.seed else []
private def thinOnlineTapes (lower : ThinOnlineDecision) (f : ThinOnlineFields) : ThinOnlineTapes :=
  Fin.addCases lower (thinOnlineFields f)
private def thinOnlineCfg (height : ℕ) (label : Option ThinOnlineLabel) (lower : ThinOnlineDecision) (f : ThinOnlineFields) :
    (ThinOnlineHost height).Cfg := ⟨label,thinOnlineInitial,thinOnlineTapes lower f⟩
private abbrev ThinOnlineRun {height : ℕ} (first last : (ThinOnlineHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (ThinOnlineHost height).step first (some last) ticks

/-- Supply the original chronological queue, saved reversed seed prefix, and reversed prior thin rows. -/
def steinerUnaryLateThinReplayStart (height : ℕ) (queue seed seen : ThinOnlineWord) : (ThinOnlineHost height).Cfg :=
  thinOnlineCfg height (some .next) (fun _ => []) {seen,queue,seed}

/-- Retain the reversed thin history and saved seed after the chronological suffix is exhausted. -/
def steinerUnaryLateThinReplayHalted (height : ℕ) (seed seen : ThinOnlineWord) : (ThinOnlineHost height).Cfg :=
  thinOnlineCfg height none (fun _ => []) {seen,queue := [],seed}

private def thinOnlineThen {height : ℕ} {first middle last : (ThinOnlineHost height).Cfg} {x y : ℕ}
    (before : ThinOnlineRun first middle x) (after : ThinOnlineRun middle last y) : ThinOnlineRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinOnlineAtLow (lower : ThinOnlineDecision) (f : ThinOnlineFields) (i : Fin 66) :
    thinOnlineTapes lower f (thinOnlineLow i)=lower i := by simp [thinOnlineTapes,thinOnlineLow,Fin.castAddEmb_apply]
private theorem thinOnlineAtHigh (lower : ThinOnlineDecision) (f : ThinOnlineFields) (i : Fin 16) :
    thinOnlineTapes lower f (thinOnlineHigh i)=thinOnlineFields f i := by simp [thinOnlineTapes,thinOnlineHigh]
private theorem thinOnlineApart (i : Fin 66) (j : Fin 16) : thinOnlineLow i≠thinOnlineHigh j := by
  intro same
  have vals : i.val=66+j.val := congrArg Fin.val same
  omega

private def thinOnlineFrameBank (input : ThinOnlineWord) : ThinOnlineDecision := Function.update (fun _ => []) 56 input
private theorem thinOnlineEmptyFrame : thinOnlineFrameBank []=(fun _ => []) := Function.update_eq_self ..

private theorem thinOnlineMountFrame (fields : ThinOnlineFields) (input : ThinOnlineWord) (child : Fin 5 → ThinOnlineWord)
    (layout : child=(![fields.queue,[],fields.seed,input,[]] : Fin 5 → ThinOnlineWord)) :
    StackIndexEmbedding.tapesAt thinOnlineFrameSlots (fun i => (child i).map id)
      (thinOnlineTapes (fun _ => []) {fields with queue := [],seed := []})=thinOnlineTapes (thinOnlineFrameBank input) fields := by
  subst child
  funext p
  by_cases mapped : ∃ i,thinOnlineFrameSlots i=p
  · obtain ⟨i,rfl⟩ := mapped
    rw [StackIndexEmbedding.tapesAt_image,List.map_id]
    fin_cases i
    · exact (thinOnlineAtHigh _ _ 12).symm
    · exact (thinOnlineAtHigh _ _ 13).symm
    · exact (thinOnlineAtHigh _ _ 14).symm
    · change input=thinOnlineTapes (thinOnlineFrameBank input) fields (thinOnlineLow 56)
      rw [thinOnlineAtLow]
      simp [thinOnlineFrameBank]
    · exact (thinOnlineAtHigh _ _ 15).symm
  · have outside (i : Fin 5) : thinOnlineFrameSlots i≠p := fun equal => mapped ⟨i,equal⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    refine Fin.addCases (motive := fun p => (∀ i,thinOnlineFrameSlots i≠p)→
      thinOnlineTapes (fun _ => []) {fields with queue := [],seed := []} p=thinOnlineTapes (thinOnlineFrameBank input) fields p) ?_ ?_ p outside
    · intro i missing
      have different : i≠56 := by
        rintro rfl
        exact missing 3 rfl
      simp only [show Fin.castAdd 16 i=thinOnlineLow i from rfl,thinOnlineAtLow,thinOnlineFrameBank,Function.update_of_ne different]
    · intro i missing
      have queue : i≠12 := by
        rintro rfl
        exact missing 0 rfl
      have seed : i≠14 := by
        rintro rfl
        exact missing 2 rfl
      simp only [show Fin.natAdd 66 i=thinOnlineHigh i from rfl,thinOnlineAtHigh,thinOnlineFields,queue,seed,ite_false]

private def thinOnlineBegin {height : ℕ} (f : ThinOnlineFields) (nonempty : f.queue≠[]) :
    ThinOnlineRun (thinOnlineCfg height (some .next) (fun _ => []) f)
      (thinOnlineCfg height (some (.frame ThinOnlineFrame.main)) (fun _ => []) f) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have atQueue : thinOnlineTapes (fun _ => []) f (thinOnlineHigh 12)=f.queue := thinOnlineAtHigh _ _ 12
  change some (TM2.stepAux (thinOnlineProgram height .next) thinOnlineInitial (thinOnlineTapes (fun _ => []) f))=_
  simp only [thinOnlineProgram,TM2.stepAux,atQueue]
  cases shape : f.queue with
  | nil => exact (nonempty shape).elim
  | cons head tail => rfl

private def thinOnlineEnd (height : ℕ) (seed seen : ThinOnlineWord) :
    ThinOnlineRun (steinerUnaryLateThinReplayStart height [] seed seen)
      (steinerUnaryLateThinReplayHalted height seed seen) 1 := ⟨⟨1,rfl⟩,le_rfl⟩

private noncomputable def thinOnlineFrameRun {height n : ℕ} (graph rest : List (ThinOnlineArc n)) (demand : ThinOnlineArc n)
    (tape : List Bool) (seen : ThinOnlineWord) :
    let queue := encodeSteinerUnaryCutRowStream (demand::rest)
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let remaining := encodeSteinerUnaryCutRowStream rest
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape []
    ThinOnlineRun (steinerUnaryLateThinReplayStart height queue seed seen)
      (thinOnlineCfg height (some (.insert (ThinOnlineStep height).main)) (thinOnlineFrameBank input) {seen,queue := remaining,seed})
      (2*seed.length+2*(steinerUnaryOriginalLateDemand demand).length+5) := by
  intro queue seed remaining input
  let f : ThinOnlineFields := {seen,queue,seed}
  let g : ThinOnlineFields := {f with queue := remaining}
  let first := steinerUnaryLateHubFrameStart queue seed []
  let last := steinerUnaryLateHubFrameHalted remaining seed input
  let extra := thinOnlineTapes (fun _ => []) {f with queue := [],seed := []}
  let resume := ThinOnlineLabel.insert (ThinOnlineStep height).main
  let mount := StackIndexEmbedding.mountedReturn thinOnlineFrameSlots thinOnlineFrameTag resume extra
  have child := StackIndexEmbedding.mountedReturn_run thinOnlineFrameSlots thinOnlineFrameTag resume extra
    (base:=ThinOnlineFrame.m) (host:=thinOnlineProgram height) (fun _ => rfl)
    (steinerUnaryLateHubFrameMachine_run graph rest demand tape [])
  have entered : mount first=thinOnlineCfg height (some (.frame ThinOnlineFrame.main)) (fun _ => []) f := by
    apply congrArg (fun t : ThinOnlineTapes => (⟨some (.frame ThinOnlineFrame.main),thinOnlineInitial,t⟩ : (ThinOnlineHost height).Cfg))
    rw [← thinOnlineEmptyFrame]
    exact thinOnlineMountFrame f [] first.stk rfl
  have returned : mount last=thinOnlineCfg height (some resume) (thinOnlineFrameBank input) g := by
    apply congrArg (fun t : ThinOnlineTapes => (⟨some resume,thinOnlineInitial,t⟩ : (ThinOnlineHost height).Cfg))
    exact thinOnlineMountFrame g input last.stk rfl
  change ThinOnlineRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  have live : f.queue≠[] := by
    change encodeSteinerUnaryCutRowStream (demand::rest)≠[]
    simp only [encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
      List.map_append,List.map_replicate,List.map_cons]
    simp
  have all := thinOnlineThen (thinOnlineBegin (height:=height) f live) child
  simpa only [steinerUnaryLateThinReplayStart,f,g,Nat.add_comm 1,Nat.add_assoc] using all

private def thinOnlineSavedPart (seen : ThinOnlineWord) : Fin 12 → ThinOnlineWord := fun i => if i=7 then seen else []

private theorem thinOnlineStepMount (lower : ThinOnlineDecision) (f : ThinOnlineFields) (child : Fin 78 → ThinOnlineWord)
    (chart : child=Fin.addCases (motive:=fun _ => ThinOnlineWord) lower (thinOnlineSavedPart f.seen)) :
    StackIndexEmbedding.tapesAt thinOnlineStepSlots (fun i => (child i).map id) (thinOnlineTapes (fun _ => []) {f with seen := []})=
      thinOnlineTapes lower f := by
  subst child
  funext p
  by_cases joined : ∃ i,thinOnlineStepSlots i=p
  · obtain ⟨i,rfl⟩ := joined
    rw [StackIndexEmbedding.tapesAt_image,List.map_id]
    refine Fin.addCases (motive := fun i => Fin.addCases (motive:=fun _ => ThinOnlineWord) lower (thinOnlineSavedPart f.seen) i =
      thinOnlineTapes lower f (thinOnlineStepSlots i)) ?_ ?_ i
    · intro j
      rw [Fin.addCases_left]
      exact (thinOnlineAtLow lower f j).symm
    · intro j
      rw [Fin.addCases_right]
      change thinOnlineSavedPart f.seen j=thinOnlineTapes lower f (thinOnlineHigh (Fin.castAdd 4 j))
      rw [thinOnlineAtHigh]
      have atSeen : Fin.castAdd 4 j=7 ↔ j=7 := by
        change Fin.castAddEmb 4 j=Fin.castAddEmb 4 7 ↔ j=7
        exact (Fin.castAddEmb 4).injective.eq_iff
      have awayQueue : (Fin.castAdd 4 j : Fin 16)≠12 := by
        intro equal
        have values : j.val=12 := congrArg Fin.val equal
        omega
      have awaySeed : (Fin.castAdd 4 j : Fin 16)≠14 := by
        intro equal
        have values : j.val=14 := congrArg Fin.val equal
        omega
      simp only [thinOnlineSavedPart,thinOnlineFields,atSeen,awayQueue,awaySeed,ite_false]
  · have outside (i : Fin 78) : thinOnlineStepSlots i≠p := fun same => joined ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    refine Fin.addCases (motive := fun p => (∀ i,thinOnlineStepSlots i≠p) →
      thinOnlineTapes (fun _ => []) {f with seen := []} p=thinOnlineTapes lower f p) ?_ ?_ p outside
    · intro i out
      exact (out (Fin.castAdd 12 i) rfl).elim
    · intro i out
      have away : i≠7 := by
        rintro rfl
        exact out 73 rfl
      simp only [show Fin.natAdd 66 i=thinOnlineHigh i from rfl,thinOnlineAtHigh,thinOnlineFields,away,ite_false]

private theorem thinOnlineStepStartChart (height : ℕ) (input seen : ThinOnlineWord) :
    (steinerUnaryOriginalLateThinInsertionStart height input seen).stk=Fin.addCases (motive:=fun _ => ThinOnlineWord)
      (thinOnlineFrameBank input) (thinOnlineSavedPart seen) := by
  rw [steinerUnaryOriginalLateThinInsertionStart_stk]
  funext p
  refine Fin.addCases (motive := fun i => (if i=56 then input else if i=73 then seen else []) =
    Fin.addCases (motive:=fun _ => ThinOnlineWord) (thinOnlineFrameBank input) (thinOnlineSavedPart seen) i) ?_ ?_ p
  · intro i
    rw [Fin.addCases_left]
    have atFrame : Fin.castAdd 12 i=56 ↔ i=56 := by
      change Fin.castAddEmb 12 i=Fin.castAddEmb 12 56 ↔ i=56
      exact (Fin.castAddEmb 12).injective.eq_iff
    have away : (Fin.castAdd 12 i : Fin 78)≠73 := by
      intro equal
      have values : i.val=73 := congrArg Fin.val equal
      omega
    by_cases eq : i=56
    · subst i
      rfl
    · simp only [atFrame,eq,away,ite_false,thinOnlineFrameBank,Function.update_of_ne eq]
  · intro i
    rw [Fin.addCases_right]
    have away : (Fin.natAdd 66 i : Fin 78)≠56 := by
      intro equal
      have values : 66+i.val=56 := congrArg Fin.val equal
      omega
    have atSeen : Fin.natAdd 66 i=73 ↔ i=7 := by
      change Fin.natAddEmb 66 i=Fin.natAddEmb 66 7 ↔ i=7
      exact (Fin.natAddEmb 66).injective.eq_iff
    simp only [away,atSeen,ite_false,thinOnlineSavedPart]

private noncomputable def thinOnlineReturned {n : ℕ} (height : ℕ) (graph : List (ThinOnlineArc n))
    (demand : ThinOnlineArc n) (tape : List Bool) : ThinOnlineDecision :=
  Function.update (steinerUnaryOriginalLateThinCandidateFinal height graph demand tape []).stk 64 []

private noncomputable def thinOnlineStepRun {height n : ℕ} (graph seen : List (ThinOnlineArc n))
    (demand : ThinOnlineArc n) (tape : List Bool) (queue seed : ThinOnlineWord) :
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape []
    let old := encodeSteinerUnaryCutRowStream seen
    let answer := encodeSteinerUnaryCutRowStream (steinerUnaryOriginalLateThinInsertionRows height graph tape demand seen)
    ThinOnlineRun (thinOnlineCfg height (some (.insert (ThinOnlineStep height).main)) (thinOnlineFrameBank input) {seen := old,queue,seed})
      (thinOnlineCfg height (some .drain) (thinOnlineReturned height graph demand tape) {seen := answer,queue,seed})
      ((steinerUnaryOriginalLateThinInsertionClock height).eval (input.length+old.length)) := by
  intro input old answer
  let f : ThinOnlineFields := {seen := old,queue,seed}
  let g : ThinOnlineFields := {f with seen := answer}
  let first := steinerUnaryOriginalLateThinInsertionStart height input old
  let last := steinerUnaryOriginalLateThinInsertionFinal height graph tape demand seen []
  let extra := thinOnlineTapes (fun _ => []) {f with seen := []}
  let mount := StackIndexEmbedding.mountedReturn thinOnlineStepSlots thinOnlineStepTag .drain extra
  have run := StackIndexEmbedding.mountedReturn_run thinOnlineStepSlots thinOnlineStepTag .drain extra
    (base:=(ThinOnlineStep height).m) (host:=thinOnlineProgram height) (fun _ => rfl)
    (steinerUnaryOriginalLateThinInsertionMachine_run height graph tape demand seen [])
  have entered : mount first=thinOnlineCfg height (some (.insert (ThinOnlineStep height).main)) (thinOnlineFrameBank input) f := by
    apply congrArg (fun t : ThinOnlineTapes => (⟨some (.insert (ThinOnlineStep height).main),thinOnlineInitial,t⟩ : (ThinOnlineHost height).Cfg))
    exact thinOnlineStepMount _ f first.stk (thinOnlineStepStartChart height input old)
  have returned : mount last=thinOnlineCfg height (some .drain) (thinOnlineReturned height graph demand tape) g := by
    apply congrArg (fun t : ThinOnlineTapes => (⟨some .drain,thinOnlineInitial,t⟩ : (ThinOnlineHost height).Cfg))
    exact thinOnlineStepMount _ g last.stk
      (steinerUnaryOriginalLateThinInsertionHalted_stk height (thinOnlineReturned height graph demand tape) answer)
  change ThinOnlineRun (mount first) (mount last) _ at run
  rw [entered,returned] at run
  exact run

private theorem thinOnlineSetLow (lower : ThinOnlineDecision) (f : ThinOnlineFields) (i : Fin 66) (word : ThinOnlineWord) :
    Function.update (thinOnlineTapes lower f) (thinOnlineLow i) word=thinOnlineTapes (Function.update lower i word) f := by
  funext p
  refine Fin.addCases (motive := fun p => Function.update (thinOnlineTapes lower f) (thinOnlineLow i) word p=
    thinOnlineTapes (Function.update lower i word) f p) ?_ ?_ p
  · intro j
    change Function.update (thinOnlineTapes lower f) (thinOnlineLow i) word (thinOnlineLow j)=
      thinOnlineTapes (Function.update lower i word) f (thinOnlineLow j)
    by_cases same : j=i
    · subst j
      simp only [Function.update_self,thinOnlineAtLow]
    · have apart : thinOnlineLow j≠thinOnlineLow i := fun h => same (thinOnlineLow.injective h)
      simp only [Function.update_of_ne apart,thinOnlineAtLow,Function.update_of_ne same]
  · intro j
    change Function.update (thinOnlineTapes lower f) (thinOnlineLow i) word (thinOnlineHigh j)=
      thinOnlineTapes (Function.update lower i word) f (thinOnlineHigh j)
    simp only [Function.update_of_ne (thinOnlineApart i j).symm,thinOnlineAtHigh]

private theorem thinOnlineMountDrain (lower : ThinOnlineDecision) (f : ThinOnlineFields) :
    StackIndexEmbedding.tapesAt thinOnlineLow (fun i => (lower i).map id) (thinOnlineTapes (fun _ => []) f)=
      thinOnlineTapes lower f := by
  funext p
  refine Fin.addCases (motive := fun p => StackIndexEmbedding.tapesAt thinOnlineLow (fun i => (lower i).map id)
    (thinOnlineTapes (fun _ => []) f) p=thinOnlineTapes lower f p) ?_ ?_ p
  · intro i
    change StackIndexEmbedding.tapesAt thinOnlineLow (fun j => (lower j).map id)
      (thinOnlineTapes (fun _ => []) f) (thinOnlineLow i)=thinOnlineTapes lower f (thinOnlineLow i)
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,thinOnlineAtLow]
  · intro i
    change StackIndexEmbedding.tapesAt thinOnlineLow (fun j => (lower j).map id)
      (thinOnlineTapes (fun _ => []) f) (thinOnlineHigh i)=thinOnlineTapes lower f (thinOnlineHigh i)
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun j => thinOnlineApart j i),thinOnlineAtHigh,thinOnlineAtHigh]

private noncomputable def thinOnlineReset {height : ℕ} (lower : ThinOnlineDecision) (f : ThinOnlineFields) :
    ThinOnlineRun (thinOnlineCfg height (some .drain) lower f) (thinOnlineCfg height (some .next) (fun _ => []) f)
      (StackTapeDrain.mass lower+2) := by
  let mark : ThinOnlineWord := [steinerGraphSeedEarlyDivider]
  let tagged := thinOnlineFrameBank mark
  let first : TM2.Cfg (fun _ : Fin 66 => ThinOnlineSymbol) Unit ThinOnlineRegister := ⟨some (),thinOnlineInitial,lower⟩
  let last : TM2.Cfg (fun _ : Fin 66 => ThinOnlineSymbol) Unit ThinOnlineRegister := ⟨none,thinOnlineInitial,tagged⟩
  let rest := thinOnlineTapes (fun _ => []) f
  let mount := StackIndexEmbedding.mountedReturn thinOnlineLow thinOnlineDrainTag .clean rest
  have run := StackIndexEmbedding.mountedReturn_run thinOnlineLow thinOnlineDrainTag .clean rest
    (base:=fun _ => thinOnlineDrain.code) (host:=thinOnlineProgram height) (fun _ => rfl)
    (thinOnlineDrain.run (host:=fun _ => thinOnlineDrain.code) rfl lower)
  have entered : mount first=thinOnlineCfg height (some .drain) lower f := by
    apply congrArg (fun t : ThinOnlineTapes => (⟨some .drain,thinOnlineInitial,t⟩ : (ThinOnlineHost height).Cfg))
    exact thinOnlineMountDrain lower f
  have returned : mount last=thinOnlineCfg height (some .clean) tagged f := by
    apply congrArg (fun t : ThinOnlineTapes => (⟨some .clean,thinOnlineInitial,t⟩ : (ThinOnlineHost height).Cfg))
    exact thinOnlineMountDrain tagged f
  change ThinOnlineRun (mount first) (mount last) _ at run
  rw [entered,returned] at run
  have clean : ThinOnlineRun (thinOnlineCfg height (some .clean) tagged f) (thinOnlineCfg height (some .next) (fun _ => []) f) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some .next,thinOnlineInitial,Function.update (thinOnlineTapes tagged f) (thinOnlineLow 56)
      ((thinOnlineTapes tagged f (thinOnlineLow 56)).tail)⟩ : (ThinOnlineHost height).Cfg)=_
    have head : tagged 56=mark := by simp [tagged,thinOnlineFrameBank]
    rw [thinOnlineAtLow,head,show mark.tail=[] from rfl,thinOnlineSetLow]
    have cleared : Function.update tagged 56 []=(fun _ => []) := by
      change Function.update (Function.update (fun _ : Fin 66 => []) 56 mark) 56 []=_
      rw [Function.update_idem]
      exact Function.update_eq_self ..
    rw [cleared]
    rfl
  simpa only [Nat.add_assoc] using thinOnlineThen run clean

private theorem thinOnlinePolynomialMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private theorem thinOnlineEraseBound {height n : ℕ} (graph seen : List (ThinOnlineArc n))
    (demand : ThinOnlineArc n) (tape : List Bool) (width : ℕ)
    (fits : (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length+(encodeSteinerUnaryCutRowStream seen).length≤width) :
    StackTapeDrain.mass (thinOnlineReturned height graph demand tape)≤
      66*(width+steinerFinTM2PushBound (ThinOnlineStep height)*(steinerUnaryOriginalLateThinInsertionClock height).eval width) := by
  let input := encodeSteinerUnaryOriginalLateDecision graph demand tape []
  let old := encodeSteinerUnaryCutRowStream seen
  let first := steinerUnaryOriginalLateThinInsertionStart height input old
  let final := steinerUnaryOriginalLateThinInsertionFinal height graph tape demand seen []
  let result := encodeSteinerUnaryCutRowStream (steinerUnaryOriginalLateThinInsertionRows height graph tape demand seen)
  let clock := steinerUnaryOriginalLateThinInsertionClock height
  have native : EvalsToInTime (ThinOnlineStep height).step first (some final) (clock.eval (input.length+old.length)) :=
    steinerUnaryOriginalLateThinInsertionMachine_run height graph tape demand seen []
  have finalShape := steinerUnaryOriginalLateThinInsertionHalted_stk height (thinOnlineReturned height graph demand tape) result
  have actual (i : Fin 66) : final.stk (Fin.castAdd 12 i)=thinOnlineReturned height graph demand tape i := by
    change (steinerUnaryOriginalLateThinInsertionHalted height (thinOnlineReturned height graph demand tape) result).stk (Fin.castAdd 12 i)=_
    rw [finalShape,Fin.addCases_left]
  have ordered : clock.eval (input.length+old.length)≤clock.eval width := thinOnlinePolynomialMono _ fits
  have fit (i : Fin 66) : (first.stk (Fin.castAdd 12 i)).length≤width := by
    change ((steinerUnaryOriginalLateThinInsertionStart height input old).stk (Fin.castAdd 12 i)).length≤width
    rw [steinerUnaryOriginalLateThinInsertionStart_stk]
    change input.length+old.length≤width at fits
    change (if Fin.castAdd 12 i=(56 : Fin 78) then input else if Fin.castAdd 12 i=(73 : Fin 78) then old else []).length≤width
    split_ifs <;> (try rw [List.length_nil]) <;> omega
  calc
    StackTapeDrain.mass (thinOnlineReturned height graph demand tape) ≤ ∑ _ : Fin 66,
        (width+steinerFinTM2PushBound (ThinOnlineStep height)*clock.eval width) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← actual i]
      exact (steinerFinTM2FrameLength_le (ThinOnlineStep height) native (Fin.castAdd 12 i)).trans
        (Nat.add_le_add (fit i) (Nat.mul_le_mul_left _ ordered))
    _ = _ := by simp [clock,Nat.mul_comm]

private noncomputable def thinOnlineRoundClock (height : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let width := X+Polynomial.C 1
  let step := (steinerUnaryOriginalLateThinInsertionClock height).comp width
  step+Polynomial.C 66*(width+Polynomial.C (steinerFinTM2PushBound (ThinOnlineStep height))*step)+Polynomial.C 2*X+Polynomial.C 7

private noncomputable def thinOnlineRoundRun {height n : ℕ} (graph seen : List (ThinOnlineArc n))
    (demand : ThinOnlineArc n) (rest : List (ThinOnlineArc n)) (tape : List Bool) (size : ℕ)
    (fits : (steinerUnaryLateHubSeedPrefix graph tape).length+(steinerUnaryOriginalLateDemand demand).length+
      (encodeSteinerUnaryCutRowStream seen).length≤size) :
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let initial := encodeSteinerUnaryCutRowStream seen
    let answer := encodeSteinerUnaryCutRowStream (steinerUnaryOriginalLateThinInsertionRows height graph tape demand seen)
    ThinOnlineRun (steinerUnaryLateThinReplayStart height (encodeSteinerUnaryCutRowStream (demand::rest)) seed initial)
      (steinerUnaryLateThinReplayStart height (encodeSteinerUnaryCutRowStream rest) seed answer)
      ((thinOnlineRoundClock height).eval size) := by
  intro seed initial answer
  let queue := encodeSteinerUnaryCutRowStream rest
  let input := encodeSteinerUnaryOriginalLateDecision graph demand tape []
  let stored := thinOnlineReturned height graph demand tape
  have frame := thinOnlineFrameRun (height:=height) graph rest demand tape initial
  have step := thinOnlineStepRun (height:=height) graph seen demand tape queue seed
  have clean := thinOnlineReset (height:=height) stored {seen := answer,queue,seed}
  have run := thinOnlineThen (thinOnlineThen frame step) clean
  have actual : input.length=seed.length+(steinerUnaryOriginalLateDemand demand).length+1 := by
    simp only [input,seed,steinerUnaryLateHubSeedPrefix,encodeSteinerUnaryOriginalLateDecision,List.length_append,
      List.length_reverse,List.length_cons,List.length_nil]
    omega
  change seed.length+(steinerUnaryOriginalLateDemand demand).length+initial.length≤size at fits
  have wider : input.length+initial.length≤size+1 := by omega
  have spent : (steinerUnaryOriginalLateThinInsertionClock height).eval (input.length+initial.length)≤
      (steinerUnaryOriginalLateThinInsertionClock height).eval (size+1) := thinOnlinePolynomialMono _ wider
  have erase := thinOnlineEraseBound (height:=height) graph seen demand tape (size+1) wider
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (2*seed.length+2*(steinerUnaryOriginalLateDemand demand).length+5)+
    (steinerUnaryOriginalLateThinInsertionClock height).eval (input.length+initial.length)+(StackTapeDrain.mass stored+2)≤_
  change StackTapeDrain.mass stored≤_ at erase
  simp only [thinOnlineRoundClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

private noncomputable def thinOnlineRunFrom {height n : ℕ} (graph : List (ThinOnlineArc n)) (tape : List Bool)
    (seen requests : List (ThinOnlineArc n)) (size : ℕ)
    (fits : (steinerUnaryLateHubSeedPrefix graph tape).length+(encodeSteinerUnaryCutRowStream requests).length+
      (encodeSteinerUnaryCutRowStream seen).length≤size) :
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let selected := steinerUnaryLateThinReplayRows height graph tape seen.reverse requests
    ThinOnlineRun (steinerUnaryLateThinReplayStart height (encodeSteinerUnaryCutRowStream requests) seed (encodeSteinerUnaryCutRowStream seen))
      (steinerUnaryLateThinReplayHalted height seed (encodeSteinerUnaryCutRowStream selected.reverse))
      (requests.length*(thinOnlineRoundClock height).eval size+1) := by
  induction requests generalizing seen with
  | nil =>
    intro seed selected
    have result : selected.reverse=seen := by
      simp [selected,steinerUnaryLateThinReplayRows,steinerUnaryLateThinCandidates,insertListWithChecks]
    rw [result]
    change ThinOnlineRun (steinerUnaryLateThinReplayStart height [] seed (encodeSteinerUnaryCutRowStream seen))
      (steinerUnaryLateThinReplayHalted height seed (encodeSteinerUnaryCutRowStream seen))
      (([] : List (ThinOnlineArc n)).length*(thinOnlineRoundClock height).eval size+1)
    simpa only [List.length_nil,Nat.zero_mul,Nat.zero_add] using
      thinOnlineEnd height seed (encodeSteinerUnaryCutRowStream seen)
  | cons demand rest ih =>
    intro seed selected
    let next := steinerUnaryOriginalLateThinInsertionRows height graph tape demand seen
    have queueShape : encodeSteinerUnaryCutRowStream (demand::rest)=
        steinerUnaryOriginalLateDemand demand++encodeSteinerUnaryCutRowStream rest := by
      change (encodeSteinerUnaryCutRowStream ([demand]++rest))=_
      rw [steinerUnaryOriginalLateDemand_bare]
      simp only [encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]
    rw [queueShape,List.length_append] at fits
    have roundFits : (steinerUnaryLateHubSeedPrefix graph tape).length+(steinerUnaryOriginalLateDemand demand).length+
        (encodeSteinerUnaryCutRowStream seen).length≤size := by omega
    have budget := steinerUnaryOriginalLateThinInsertionRows_length_le height graph tape demand seen
    change (encodeSteinerUnaryCutRowStream next).length≤(encodeSteinerUnaryCutRowStream seen).length+
      (steinerUnaryOriginalLateDemand demand).length at budget
    have tailFits : (steinerUnaryLateHubSeedPrefix graph tape).length+(encodeSteinerUnaryCutRowStream rest).length+
        (encodeSteinerUnaryCutRowStream next).length≤size := by omega
    have correspond : selected=steinerUnaryLateThinReplayRows height graph tape next.reverse rest := by
      change steinerUnaryLateThinReplayRows height graph tape seen.reverse (demand::rest)=_
      rw [steinerUnaryLateThinReplayRows_cons,List.reverse_reverse]
      rfl
    have run := thinOnlineRoundRun (height:=height) graph seen demand rest tape size roundFits
    have nextRun := ih next tailFits
    have all := thinOnlineThen run nextRun
    rw [correspond]
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Charge every one-request worker and reset at the original framed input size. -/
noncomputable def steinerUnaryLateThinReplayClock (height : ℕ) : Polynomial ℕ :=
  Polynomial.X*thinOnlineRoundClock height+Polynomial.C 1

/-- Read each original late request once and retain the exact reverse row order of the thin trace. -/
noncomputable def steinerUnaryLateThinReplayMachine_run {n : ℕ} (height : ℕ) (graph : List (ThinOnlineArc n))
    (tape : List Bool) (history requests : List (ThinOnlineArc n)) :
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let queue := encodeSteinerUnaryCutRowStream requests
    let seen := encodeSteinerUnaryCutRowStream history.reverse
    let answer := steinerUnaryLateThinReplayRows height graph tape history requests
    let size := seed.length+queue.length+seen.length
    ThinOnlineRun (steinerUnaryLateThinReplayStart height queue seed seen)
      (steinerUnaryLateThinReplayHalted height seed (encodeSteinerUnaryCutRowStream answer.reverse))
      ((steinerUnaryLateThinReplayClock height).eval size) := by
  intro seed queue seen answer size
  have run := thinOnlineRunFrom (height:=height) graph tape history.reverse requests size le_rfl
  have exactHistory : history.reverse.reverse=history := List.reverse_reverse _
  change ThinOnlineRun (steinerUnaryLateThinReplayStart height queue seed seen)
    (steinerUnaryLateThinReplayHalted height seed (encodeSteinerUnaryCutRowStream
      (steinerUnaryLateThinReplayRows height graph tape history.reverse.reverse requests).reverse)) _ at run
  rw [exactHistory] at run
  have count : requests.length≤queue.length := by
    simpa only [queue,encodeSteinerUnaryCutRowStream,List.length_map] using
      steinerUnaryArcRows_count_le_frame (requests.map steinerUnaryArcValues)
  have countFits : requests.length≤size := by dsimp only [size]; omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryLateThinReplayClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ countFits) _

end OnlineReachabilityPreservers
