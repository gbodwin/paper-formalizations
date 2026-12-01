import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThickMissMachine
import OnlineReachabilityPreservers.SteinerUnaryLateHubFrameMachine
import OnlineReachabilityPreservers.SteinerStackDrain

/-! Carry the missed-thick indicators across the revealed late requests. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThickReplaySymbol := SteinerGraphSeedStartSymbol
private abbrev ThickReplayWord := List ThickReplaySymbol
private abbrev ThickReplayPorts := Fin (66+6)
private abbrev ThickReplayFrame := steinerUnaryLateHubFrameMachine
private abbrev ThickReplayOne (height : ℕ) := steinerUnaryOriginalLateThickMissMachine height

private instance : Fintype ThickReplaySymbol := (ThickReplayOne 0).Γk₀Fin
private instance : Fintype ThickReplayFrame.Λ := ThickReplayFrame.ΛFin
private instance : Fintype (ThickReplayOne 0).Λ := (ThickReplayOne 0).ΛFin
private instance : Fintype (ThickReplayOne 0).σ := (ThickReplayOne 0).σFin

private inductive ThickReplayLabel where
  | next
  | frame (stage : ThickReplayFrame.Λ)
  | one (stage : (ThickReplayOne 0).Λ)
  | drain | clean
  deriving Fintype

private abbrev ThickReplayRegister := Option ThickReplaySymbol × (ThickReplayOne 0).σ
private abbrev ThickReplayCode :=
  StackMachineTag.Program ThickReplayPorts ThickReplaySymbol ThickReplayLabel ThickReplayRegister
private def thickReplayRecord (seen : Option ThickReplaySymbol) : ThickReplayRegister := (seen,(ThickReplayOne 0).initialState)
private def thickReplayInitial : ThickReplayRegister := thickReplayRecord none
private def thickReplayGoto (stage : ThickReplayLabel) : ThickReplayCode :=
  load (fun _ => thickReplayInitial) (goto fun _ => stage)

private def thickReplayLowSlots : Fin 66 ↪ ThickReplayPorts := Fin.castAddEmb 6
private def thickReplayOneSlots : Fin 67 ↪ ThickReplayPorts := Fin.castAddEmb 5
private def thickReplayFrameSlots : Fin 5 ↪ ThickReplayPorts where
  toFun := ![67,68,69,56,70]
  inj' := by
    intro a b same
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def thickReplayFrameTag : StackMachineTag ThickReplaySymbol ThickReplaySymbol ThickReplayFrame.Λ
    ThickReplayLabel ThickReplayFrame.σ ThickReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := thickReplayRecord
  readRegister := Prod.fst
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thickReplayOneTag : StackMachineTag ThickReplaySymbol ThickReplaySymbol (ThickReplayOne 0).Λ
    ThickReplayLabel (ThickReplayOne 0).σ ThickReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .one
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thickReplayDrainTag : StackMachineTag ThickReplaySymbol ThickReplaySymbol Unit ThickReplayLabel
    ThickReplayRegister ThickReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel _ := .drain
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thickReplayDrain : StackTapeDrain (Fin 66) ThickReplaySymbol Unit ThickReplayRegister where
  ports := List.finRange 66
  complete := List.mem_finRange
  output := 56
  mark := steinerGraphSeedEarlyDivider
  again := ()
  initial := thickReplayInitial
  record := thickReplayRecord
  read := Prod.fst
  read_record _ := rfl

private def thickReplayProgram (height : ℕ) : ThickReplayLabel → ThickReplayCode
  | .next => peek 67 (fun _ seen => thickReplayRecord seen) <|
      branch (fun r => r.1.isSome) (thickReplayGoto (.frame ThickReplayFrame.main)) (load (fun _ => thickReplayInitial) halt)
  | .frame stage => StackIndexEmbedding.statement thickReplayFrameSlots
      (thickReplayFrameTag.returningStatement (.one (ThickReplayOne height).main) (ThickReplayFrame.m stage))
  | .one stage => StackIndexEmbedding.statement thickReplayOneSlots
      (thickReplayOneTag.returningStatement .drain ((ThickReplayOne height).m stage))
  | .drain => StackIndexEmbedding.statement thickReplayLowSlots
      (thickReplayDrainTag.returningStatement .clean thickReplayDrain.code)
  | .clean => pop 56 (fun _ _ => thickReplayInitial) (goto fun _ => .next)

/-- Open only the current request, retain its indicator, and keep the original seed for the later requests. -/
abbrev steinerUnaryLateThickMissReplayMachine (height : ℕ) : FinTM2 where
  K := ThickReplayPorts
  k₀ := 67
  k₁ := 66
  Γ _ := ThickReplaySymbol
  Λ := ThickReplayLabel
  σ := ThickReplayRegister
  main := .next
  initialState := thickReplayInitial
  m := thickReplayProgram height

private abbrev ThickReplayHost := steinerUnaryLateThickMissReplayMachine
private abbrev ThickReplayTapes := ThickReplayPorts → ThickReplayWord
private abbrev ThickReplayLow := Fin 66 → ThickReplayWord
private def thickReplayTapes (low : ThickReplayLow) (marks queue seed carry : ThickReplayWord) : ThickReplayTapes :=
  Fin.addCases low (![marks,queue,[],seed,[],carry] : Fin 6 → ThickReplayWord)
private def thickReplayCfg (height : ℕ) (stage : Option ThickReplayLabel) (tapes : ThickReplayTapes) :
    (ThickReplayHost height).Cfg := ⟨stage,thickReplayInitial,tapes⟩
private abbrev ThickReplayRun {height : ℕ} (first last : (ThickReplayHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (ThickReplayHost height).step first (some last) ticks

/-- The current reveal queue is separate from the marker stream and the original seed. -/
def steinerUnaryLateThickMissReplayReady (height : ℕ) (queue seed marks carry : ThickReplayWord) :
    (ThickReplayHost height).Cfg :=
  thickReplayCfg height (some .next) (thickReplayTapes (fun _ => []) marks queue seed carry)

/-- The completed trace returns the exact markers and keeps the original seed and carry. -/
def steinerUnaryLateThickMissReplayHalted (height : ℕ) (seed marks carry : ThickReplayWord) :
    (ThickReplayHost height).Cfg :=
  thickReplayCfg height none (thickReplayTapes (fun _ => []) marks [] seed carry)

private def thickReplayThen {height : ℕ} {first middle last : (ThickReplayHost height).Cfg} {x y : ℕ}
    (before : ThickReplayRun first middle x) (after : ThickReplayRun middle last y) :
    ThickReplayRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

def steinerUnaryLateThickMissReplayMachine_empty (height : ℕ) (seed marks carry : ThickReplayWord) :
    ThickReplayRun (steinerUnaryLateThickMissReplayReady height [] seed marks carry)
      (steinerUnaryLateThickMissReplayHalted height seed marks carry) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩


private def thickReplayInput (word : ThickReplayWord) : ThickReplayLow := Function.update (fun _ => []) 56 word

private theorem thickReplayWordAtLow (low : ThickReplayLow) (marks queue seed carry : ThickReplayWord) (i : Fin 66) :
    thickReplayTapes low marks queue seed carry (Fin.castAdd 6 i)=low i := by
  simp only [thickReplayTapes,Fin.addCases_left]

private theorem thickReplaySetInput (low : ThickReplayLow) (marks queue seed carry word : ThickReplayWord) :
    Function.update (thickReplayTapes low marks queue seed carry) 56 word=
      thickReplayTapes (Function.update low 56 word) marks queue seed carry := by
  funext p
  refine Fin.addCases (m := 66) (n := 6) ?_ ?_ p
  · intro i
    by_cases here : i=56
    · subst i
      change Function.update (thickReplayTapes low marks queue seed carry) 56 word 56=_
      rw [Function.update_self]
      rw [thickReplayWordAtLow,Function.update_self]
    · have away : Fin.castAdd 6 i≠(56 : ThickReplayPorts) := by
        intro same
        exact here (Fin.ext (congrArg (Fin.val : ThickReplayPorts → ℕ) same))
      simp only [Function.update_of_ne away,thickReplayWordAtLow,Function.update_of_ne here]
  · intro i
    have away : Fin.natAdd 66 i≠(56 : ThickReplayPorts) := by
      intro same
      have values := congrArg Fin.val same
      change 66+i.val=56 at values
      omega
    simp only [Function.update_of_ne away,thickReplayTapes,Fin.addCases_right]

private theorem thickReplayOneInput (height : ℕ) (word : ThickReplayWord) :
    (steinerUnaryOriginalLateThinCandidateStart height word).stk=thickReplayInput word := by
  funext i
  by_cases atInput : i=56
  · subst i
    rfl
  · simp only [steinerUnaryOriginalLateThinCandidateStart,ite_eq_right atInput,thickReplayInput,
      Function.update_of_ne atInput]

private theorem thickReplayFrameWords (marks queue seed carry word : ThickReplayWord)
    (state : ThickReplayFrame.Cfg) (words : state.stk=![queue,[],seed,word,[]]) (initialQueue : ThickReplayWord) :
    StackIndexEmbedding.tapesAt thickReplayFrameSlots (fun i => (state.stk i).map id)
      (thickReplayTapes (fun _ => []) marks initialQueue seed carry)=
        thickReplayTapes (thickReplayInput word) marks queue seed carry := by
  simp only [List.map_id]
  funext port
  let wanted := thickReplayTapes (thickReplayInput word) marks queue seed carry
  let ambient := thickReplayTapes (fun _ => []) marks initialQueue seed carry
  by_cases hit : ∃ i, thickReplayFrameSlots i=port
  · obtain ⟨i,rfl⟩ := hit
    rw [StackIndexEmbedding.tapesAt_image,words]
    fin_cases i <;> rfl
  · have absent (i : Fin 5) : thickReplayFrameSlots i≠port := fun h => hit ⟨i,h⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ absent]
    change ambient port=wanted port
    refine Fin.addCases (m := 66) (n := 6) (motive := fun j => (∀ i, thickReplayFrameSlots i≠j) → ambient j=wanted j)
      ?_ ?_ port absent
    · intro i outside
      have away : i≠56 := fun h => outside 3 (by subst i; rfl)
      simp only [ambient,wanted,thickReplayWordAtLow,thickReplayInput,Function.update_of_ne away]
    · intro i outside
      fin_cases i <;> first | rfl | exact (outside 0 rfl).elim

private def thickReplayStarted (height : ℕ) (queue seed marks carry : ThickReplayWord) (live : queue≠[]) :
    ThickReplayRun (steinerUnaryLateThickMissReplayReady height queue seed marks carry)
      (thickReplayCfg height (some (.frame ThickReplayFrame.main)) (thickReplayTapes (fun _ => []) marks queue seed carry)) 1 := by
  cases queue with
  | nil => exact (live rfl).elim
  | cons head tail => exact ⟨⟨1,rfl⟩,le_rfl⟩


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private noncomputable def thickReplayFrame (height : ℕ) {n : ℕ} (graph rest : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (tape : List Bool) (marks carry : ThickReplayWord) :
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let queue := encodeSteinerUnaryCutRowStream (demand::rest)
    let later := encodeSteinerUnaryCutRowStream rest
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape []
    ThickReplayRun (thickReplayCfg height (some (.frame ThickReplayFrame.main))
        (thickReplayTapes (fun _ => []) marks queue seed carry))
      (thickReplayCfg height (some (.one (ThickReplayOne height).main))
        (thickReplayTapes (thickReplayInput input) marks later seed carry))
      (2*seed.length+2*(steinerUnaryOriginalLateDemand demand).length+4) := by
  intro seed queue later input
  let first := steinerUnaryLateHubFrameStart queue seed []
  let last := steinerUnaryLateHubFrameHalted later seed input
  let restTapes := thickReplayTapes (fun _ => []) marks queue seed carry
  let resume := ThickReplayLabel.one (ThickReplayOne height).main
  let inject := StackIndexEmbedding.mountedReturn thickReplayFrameSlots thickReplayFrameTag resume restTapes
  have run := StackIndexEmbedding.mountedReturn_run thickReplayFrameSlots thickReplayFrameTag resume restTapes
    (base := ThickReplayFrame.m) (host := thickReplayProgram height) (fun _ => rfl)
    (steinerUnaryLateHubFrameMachine_run graph rest demand tape [])
  have clear : thickReplayInput []=(fun _ => []) :=
    Function.update_eq_self (56 : Fin 66) (fun _ => [])
  have enter : inject first=thickReplayCfg height (some (.frame ThickReplayFrame.main)) restTapes := by
    apply congrArg (fun t : ThickReplayTapes => (⟨some (.frame ThickReplayFrame.main),thickReplayInitial,t⟩ : (ThickReplayHost height).Cfg))
    have shape := thickReplayFrameWords marks queue seed carry [] first rfl queue
    have vacant : thickReplayTapes (thickReplayInput []) marks queue seed carry=restTapes :=
      congrArg (fun low => thickReplayTapes low marks queue seed carry) clear
    exact shape.trans vacant
  have returned : inject last=thickReplayCfg height (some resume)
      (thickReplayTapes (thickReplayInput input) marks later seed carry) := by
    apply congrArg (fun t : ThickReplayTapes => (⟨some resume,thickReplayInitial,t⟩ : (ThickReplayHost height).Cfg))
    exact thickReplayFrameWords marks later seed carry input last rfl queue
  change ThickReplayRun (inject first) (inject last) _ at run
  rw [enter,returned] at run
  exact run

private theorem thickReplayLowMount (low : ThickReplayLow) (marks queue seed carry : ThickReplayWord) :
    StackIndexEmbedding.tapesAt thickReplayLowSlots (fun i => (low i).map id)
      (thickReplayTapes (fun _ => []) marks queue seed carry)=thickReplayTapes low marks queue seed carry := by
  simp only [List.map_id]
  funext slot
  refine Fin.addCases (m := 66) (n := 6) ?_ ?_ slot
  · intro i
    change StackIndexEmbedding.tapesAt thickReplayLowSlots low (thickReplayTapes (fun _ => []) marks queue seed carry)
      (thickReplayLowSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    exact (thickReplayWordAtLow low marks queue seed carry i).symm
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thickReplayTapes,Fin.addCases_right]
    · intro j equal
      have val := congrArg Fin.val equal
      change j.val=66+i.val at val
      omega

private theorem thickReplayOneMount (low : ThickReplayLow) (marks next queue seed carry : ThickReplayWord) :
    StackIndexEmbedding.tapesAt thickReplayOneSlots (fun i => ((Fin.addCases (m := 66) (n := 1)
      (motive := fun _ => ThickReplayWord) low (fun _ => next)) i).map id)
        (thickReplayTapes (fun _ => []) marks queue seed carry)=thickReplayTapes low next queue seed carry := by
  simp only [List.map_id]
  let child : Fin 67 → ThickReplayWord := fun i =>
    Fin.addCases (motive := fun _ => ThickReplayWord) low (fun _ : Fin 1 => next) i
  let ambient := thickReplayTapes (fun _ => []) marks queue seed carry
  change StackIndexEmbedding.tapesAt thickReplayOneSlots child ambient=_
  funext port
  refine Fin.addCases (m := 66) (n := 6) ?_ ?_ port
  · intro i
    have location : thickReplayOneSlots (Fin.castAdd 1 i)=Fin.castAdd 6 i := rfl
    change StackIndexEmbedding.tapesAt thickReplayOneSlots child ambient
      (Fin.castAdd 6 i)=thickReplayTapes low next queue seed carry (Fin.castAdd 6 i)
    rw [← location,StackIndexEmbedding.tapesAt_image]
    simp only [child,Fin.addCases_left,location,thickReplayWordAtLow]
  · intro i
    by_cases marker : i=0
    · subst i
      change StackIndexEmbedding.tapesAt thickReplayOneSlots child ambient (thickReplayOneSlots 66)=_
      rw [StackIndexEmbedding.tapesAt_image]
      rfl
    · have outside (j : Fin 67) : thickReplayOneSlots j≠Fin.natAdd 66 i := by
        intro equal
        have val := congrArg (Fin.val : ThickReplayPorts → ℕ) equal
        change j.val=66+i.val at val
        exact marker (Fin.ext (by omega))
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
      simp only [ambient,thickReplayTapes,Fin.addCases_right]
      fin_cases i <;> first | contradiction | rfl

private noncomputable def thickReplayCurrent (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (tape : List Bool) (queue seed marks carry : ThickReplayWord) :
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape []
    let result := steinerUnaryOriginalLateThinCandidateFinal height graph demand tape []
    let flagged := steinerUnaryOriginalLateThickMissFlag demand (steinerUnaryOriginalLateDecisionAnswer height graph demand tape)
    let next := steinerUnaryOriginalLateThickMissPrepend flagged marks
    ThickReplayRun (thickReplayCfg height (some (.one (ThickReplayOne height).main))
      (thickReplayTapes (thickReplayInput input) marks queue seed carry))
      (thickReplayCfg height (some .drain) (thickReplayTapes result.stk next queue seed carry))
      ((steinerUnaryOriginalLateThinCandidateClock height).eval input.length+1) := by
  intro input result flagged next
  let first := steinerUnaryOriginalLateThickMissStart height input marks
  let last := steinerUnaryOriginalLateThickMissHalted height result next
  let passive := thickReplayTapes (fun _ => []) marks queue seed carry
  let inject := StackIndexEmbedding.mountedReturn thickReplayOneSlots thickReplayOneTag .drain passive
  have child := steinerUnaryOriginalLateThickMissMachine_one height graph demand tape [] marks
  have run := StackIndexEmbedding.mountedReturn_run thickReplayOneSlots thickReplayOneTag .drain passive
    (base := (ThickReplayOne height).m) (host := thickReplayProgram height) (fun _ => rfl) child
  change ThickReplayRun (inject first) (inject last) _ at run
  have openEq : inject first=thickReplayCfg height (some (.one (ThickReplayOne height).main))
      (thickReplayTapes (thickReplayInput input) marks queue seed carry) := by
    apply congrArg (fun t : ThickReplayTapes => (⟨some (.one (ThickReplayOne height).main),thickReplayInitial,t⟩ :
      (ThickReplayHost height).Cfg))
    let low := (steinerUnaryOriginalLateThinCandidateStart height input).stk
    have layout : (inject first).stk=thickReplayTapes low marks queue seed carry :=
      thickReplayOneMount low marks marks queue seed carry
    exact layout.trans (congrArg (fun t => thickReplayTapes t marks queue seed carry) (thickReplayOneInput height input))
  have afterEq : inject last=thickReplayCfg height (some .drain) (thickReplayTapes result.stk next queue seed carry) :=
    congrArg (thickReplayCfg height (some .drain)) (thickReplayOneMount result.stk marks next queue seed carry)
  rwa [openEq,afterEq] at run

private noncomputable def thickReplayReset (height : ℕ) (low : ThickReplayLow) (marks queue seed carry : ThickReplayWord) :
    ThickReplayRun (thickReplayCfg height (some .drain) (thickReplayTapes low marks queue seed carry))
      (steinerUnaryLateThickMissReplayReady height queue seed marks carry) (StackTapeDrain.mass low+2) := by
  let marker : ThickReplayWord := [steinerGraphSeedEarlyDivider]
  let tagged := thickReplayInput marker
  let first : TM2.Cfg (fun _ : Fin 66 => ThickReplaySymbol) Unit ThickReplayRegister := ⟨some (),thickReplayInitial,low⟩
  let last : TM2.Cfg (fun _ : Fin 66 => ThickReplaySymbol) Unit ThickReplayRegister := ⟨none,thickReplayInitial,tagged⟩
  let passive := thickReplayTapes (fun _ => []) marks queue seed carry
  let mounted := StackIndexEmbedding.mountedReturn thickReplayLowSlots thickReplayDrainTag .clean passive
  have drain := StackIndexEmbedding.mountedReturn_run thickReplayLowSlots thickReplayDrainTag .clean passive
    (base := fun _ => thickReplayDrain.code) (host := thickReplayProgram height) (fun _ => rfl)
    (thickReplayDrain.run (host := fun _ => thickReplayDrain.code) rfl low)
  change ThickReplayRun (mounted first) (mounted last) _ at drain
  have start := congrArg (thickReplayCfg height (some .drain)) (thickReplayLowMount low marks queue seed carry)
  have stop := congrArg (thickReplayCfg height (some .clean)) (thickReplayLowMount tagged marks queue seed carry)
  change mounted first=_ at start
  change mounted last=_ at stop
  rw [start,stop] at drain
  have clean : ThickReplayRun (thickReplayCfg height (some .clean) (thickReplayTapes tagged marks queue seed carry))
      (steinerUnaryLateThickMissReplayReady height queue seed marks carry) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    let tapes := thickReplayTapes tagged marks queue seed carry
    have word : tapes 56=marker := rfl
    change (some ⟨some .next,thickReplayInitial,Function.update tapes 56 (tapes 56).tail⟩ :
      Option (ThickReplayHost height).Cfg)=_
    rw [word,show marker.tail=[] from rfl]
    change (some (thickReplayCfg height (some .next) (Function.update (thickReplayTapes tagged marks queue seed carry) 56 [])))=_
    rw [thickReplaySetInput]
    have clear : Function.update tagged 56 []=(fun _ => []) := by
      change Function.update (Function.update (fun _ : Fin 66 => []) 56 marker) 56 []=_
      rw [Function.update_idem]
      exact Function.update_eq_self _ _
    rw [clear]
    rfl
  simpa only [Nat.add_assoc] using thickReplayThen drain clean

/-- One exact marked reveal includes its frame, actual decision and cleared temporary tapes. -/
noncomputable def steinerUnaryLateThickMissReplayStepTime {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (tape : List Bool) : ℕ :=
  let seed := steinerUnaryLateHubSeedPrefix graph tape
  let input := encodeSteinerUnaryOriginalLateDecision graph demand tape []
  let result := steinerUnaryOriginalLateThinCandidateFinal height graph demand tape []
  1+(2*seed.length+2*(steinerUnaryOriginalLateDemand demand).length+4)+
    ((steinerUnaryOriginalLateThinCandidateClock height).eval input.length+1)+(StackTapeDrain.mass result.stk+2)

/-- Each reveal returns to the same ready boundary and preserves every later request. -/
noncomputable def steinerUnaryLateThickMissReplayMachine_one {n : ℕ} (height : ℕ) (graph rest : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (tape : List Bool) (marks carry : ThickReplayWord) :
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let flag := steinerUnaryOriginalLateThickMissFlag demand (steinerUnaryOriginalLateDecisionAnswer height graph demand tape)
    ThickReplayRun (steinerUnaryLateThickMissReplayReady height (encodeSteinerUnaryCutRowStream (demand::rest)) seed marks carry)
      (steinerUnaryLateThickMissReplayReady height (encodeSteinerUnaryCutRowStream rest) seed
        (steinerUnaryOriginalLateThickMissPrepend flag marks) carry)
      (steinerUnaryLateThickMissReplayStepTime height graph demand tape) := by
  intro seed flag
  let queue := encodeSteinerUnaryCutRowStream (demand::rest)
  let later := encodeSteinerUnaryCutRowStream rest
  let result := steinerUnaryOriginalLateThinCandidateFinal height graph demand tape []
  let next := steinerUnaryOriginalLateThickMissPrepend flag marks
  have hasInput : 1≤queue.length := by
    have capacity := steinerUnaryArcRows_count_le_frame ((demand::rest).map steinerUnaryArcValues)
    simp only [List.length_map,List.length_cons] at capacity
    have size : queue.length=(encodeSteinerUnaryArcRows ((demand::rest).map steinerUnaryArcValues)).length := by
      simp only [queue,encodeSteinerUnaryCutRowStream,List.length_map]
    omega
  have present : queue≠[] := by
    intro empty
    rw [empty,List.length_nil] at hasInput
    omega
  have gate := thickReplayStarted height queue seed marks carry present
  have frame := thickReplayFrame height graph rest demand tape marks carry
  have one := thickReplayCurrent height graph demand tape later seed marks carry
  have reset := thickReplayReset height result.stk next later seed carry
  exact thickReplayThen (thickReplayThen (thickReplayThen gate frame) one) reset

end OnlineReachabilityPreservers
