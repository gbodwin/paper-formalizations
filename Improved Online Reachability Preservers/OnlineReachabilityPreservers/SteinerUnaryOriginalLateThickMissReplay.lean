import OnlineReachabilityPreservers.SteinerUnaryLateThickMissReplay
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Start chronological missed-thick detection with the original graph and seed. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RawThickWord := List SteinerGraphSeedStartSymbol
private abbrev RawThickSymbol := SteinerGraphSeedStartSymbol
private abbrev RawThickSlots := Fin (72+2)
private abbrev RawThickWorker (height : ℕ) := steinerUnaryLateThickMissReplayMachine height

private instance : Fintype RawThickSymbol := (RawThickWorker 0).Γk₀Fin
private instance : Fintype (RawThickWorker 0).Λ := (RawThickWorker 0).ΛFin
private instance : Fintype (RawThickWorker 0).σ := (RawThickWorker 0).σFin

private inductive RawThickLabel where
  | copy | restore | delimit | run (label : (RawThickWorker 0).Λ) | finish
  deriving Fintype

private abbrev RawThickRegister := Option RawThickSymbol × (RawThickWorker 0).σ
private abbrev RawThickCode := StackMachineTag.Program RawThickSlots RawThickSymbol RawThickLabel RawThickRegister
private def rawThickRecord (seen : Option RawThickSymbol) : RawThickRegister := (seen,(RawThickWorker 0).initialState)
private def rawThickInitial : RawThickRegister := rawThickRecord none
private def rawThickMount : Fin 72 ↪ RawThickSlots := Fin.castAddEmb 2
private def rawThickEntry (height : ℕ) : RawThickLabel := .run (RawThickWorker height).main

private def rawThickCopy : StackWordCopy RawThickSlots RawThickSymbol RawThickLabel RawThickRegister where
  source := 72
  scratch := 73
  destination := 69
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .delimit
  initial := rawThickInitial
  record := rawThickRecord
  read := Prod.fst
  read_record _ := rfl

private def rawThickTag : StackMachineTag RawThickSymbol RawThickSymbol (RawThickWorker 0).Λ
    RawThickLabel (RawThickWorker 0).σ RawThickRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister register := (none,register)
  readRegister := Prod.snd
  writeLabel := .run
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawThickProgram (height : ℕ) : RawThickLabel → RawThickCode
  | .copy => rawThickCopy.scanCode
  | .restore => rawThickCopy.restorePart.code
  | .delimit => push 69 (fun _ => steinerGraphSeedEarlyDivider)
      (load (fun _ => rawThickInitial) (goto fun _ => rawThickEntry height))
  | .run label => StackIndexEmbedding.statement rawThickMount
      (rawThickTag.returningStatement .finish ((RawThickWorker height).m label))
  | .finish => load (fun _ => rawThickInitial) halt

/-- Feed the original graph and finite seed to every revealed late request. -/
abbrev steinerUnaryOriginalLateThickMissReplayMachine (height : ℕ) : FinTM2 where
  K := RawThickSlots
  k₀ := 72
  k₁ := 66
  Γ _ := RawThickSymbol
  Λ := RawThickLabel
  σ := RawThickRegister
  main := .copy
  initialState := rawThickInitial
  m := rawThickProgram height

private abbrev RawThickHost := steinerUnaryOriginalLateThickMissReplayMachine
private abbrev RawThickTapes := RawThickSlots → RawThickWord
private abbrev RawThickRun {height : ℕ} (first last : (RawThickHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (RawThickHost height).step first (some last) ticks

private def rawThickTapes (low : Fin 72 → RawThickWord) (raw : RawThickWord) : RawThickTapes :=
  Fin.addCases low (![raw,[]] : Fin 2 → RawThickWord)
private def rawThickCfg (height : ℕ) (label : Option RawThickLabel) (tapes : RawThickTapes) :
    (RawThickHost height).Cfg := ⟨label,rawThickInitial,tapes⟩

/-- Keep the original input, revealed queue and optional carried words on separate tapes. -/
def steinerUnaryOriginalLateThickMissReplayStart (height : ℕ) (raw queue prior carry : RawThickWord) : (RawThickHost height).Cfg :=
  rawThickCfg height (some .copy) (rawThickTapes (steinerUnaryLateThickMissReplayReady height queue [] prior carry).stk raw)

/-- The final machine preserves the original input as well as the worker's complete answer. -/
def steinerUnaryOriginalLateThickMissReplayHalted (height : ℕ) (raw : RawThickWord) (low : (RawThickWorker height).Cfg) :
    (RawThickHost height).Cfg :=
  rawThickCfg height none (rawThickTapes low.stk raw)

private def rawThickThen {height : ℕ} {first middle last : (RawThickHost height).Cfg} {x y : ℕ}
    (before : RawThickRun first middle x) (after : RawThickRun middle last y) : RawThickRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def rawThickMounted (height : ℕ) (raw : RawThickWord) (state : (RawThickWorker height).Cfg) :
    (RawThickHost height).Cfg :=
  StackIndexEmbedding.mountedReturn rawThickMount rawThickTag .finish (rawThickTapes (fun _ => []) raw) state

private theorem rawThickMounted_tapes (height : ℕ) (raw : RawThickWord) (state : (RawThickWorker height).Cfg) :
    (rawThickMounted height raw state).stk=rawThickTapes state.stk raw := by
  change StackIndexEmbedding.tapesAt rawThickMount (fun i => (state.stk i).map id) (rawThickTapes (fun _ => []) raw)=_
  simp only [List.map_id]
  funext port
  refine Fin.addCases (m := 72) (n := 2) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt rawThickMount state.stk (rawThickTapes (fun _ => []) raw) (rawThickMount i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [rawThickTapes,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [rawThickTapes,Fin.addCases_right]
    · intro j equal
      have values := congrArg Fin.val equal
      change j.val=72+i.val at values
      omega

private theorem rawThickSeedTape (height : ℕ) (raw queue seed prior carry : RawThickWord) :
    Function.update (rawThickTapes (steinerUnaryLateThickMissReplayReady height queue [] prior carry).stk raw) 69 seed=
      rawThickTapes (steinerUnaryLateThickMissReplayReady height queue seed prior carry).stk raw := by
  let low (word : RawThickWord) : Fin 72 → RawThickWord := fun p =>
    Fin.addCases (m := 66) (n := 6) (motive := fun _ => RawThickWord) (fun _ => []) ![prior,queue,[],word,[],carry] p
  change Function.update (rawThickTapes (low []) raw) 69 seed=rawThickTapes (low seed) raw
  funext p
  refine Fin.addCases (m := 72) (n := 2) ?_ ?_ p
  · intro k
    refine Fin.addCases (m := 66) (n := 6) ?_ ?_ k
    · intro i
      have away : Fin.castAdd 2 (Fin.castAdd 6 i)≠(69 : RawThickSlots) := by
        intro same
        have values := congrArg Fin.val same
        change i.val=69 at values
        omega
      rw [Function.update_of_ne away]
      simp only [rawThickTapes,low,Fin.addCases_left]
    · intro i
      fin_cases i <;> rfl
  · intro i
    have away : Fin.natAdd 72 i≠(69 : RawThickSlots) := by
      intro same
      have values := congrArg Fin.val same
      change 72+i.val=69 at values
      omega
    rw [Function.update_of_ne away]
    simp only [rawThickTapes,Fin.addCases_right]

private noncomputable def rawThickInitialize (height : ℕ) (raw queue prior carry : RawThickWord) :
    let seed := steinerGraphSeedEarlyDivider::raw.reverse
    RawThickRun (steinerUnaryOriginalLateThickMissReplayStart height raw queue prior carry)
      (rawThickMounted height raw (steinerUnaryLateThickMissReplayReady height queue seed prior carry))
      (2*raw.length+3) := by
  intro seed
  let first := steinerUnaryOriginalLateThickMissReplayStart height raw queue prior carry
  let copied := Function.update first.stk 69 raw.reverse
  let child := steinerUnaryLateThickMissReplayReady height queue seed prior carry
  have empty : first.stk 69=[] := rfl
  have copy := rawThickCopy.run (host := rawThickProgram height) rfl rfl raw first.stk rfl rfl
  change RawThickRun first (rawThickCfg height (some .delimit)
    (Function.update first.stk 69 (raw.reverse++first.stk 69))) _ at copy
  rw [empty,List.append_nil] at copy
  have chart : Function.update copied 69 seed=rawThickTapes child.stk raw := by
    change Function.update (Function.update first.stk 69 raw.reverse) 69 seed=_
    rw [Function.update_idem]
    exact rawThickSeedTape height raw queue seed prior carry
  have enter : RawThickRun (rawThickCfg height (some .delimit) copied) (rawThickMounted height raw child) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have top : copied 69=raw.reverse := Function.update_self (69 : RawThickSlots) raw.reverse first.stk
    change (some (TM2.stepAux (rawThickProgram height .delimit) rawThickInitial copied) : Option (RawThickHost height).Cfg)=_
    simp only [rawThickProgram,TM2.stepAux,top]
    change (some (rawThickCfg height (some (rawThickEntry height)) (Function.update copied 69 seed)))=_
    rw [chart]
    exact congrArg some ((congrArg (rawThickCfg height (some (rawThickEntry height)))
      (rawThickMounted_tapes height raw child)).symm)
  exact rawThickThen (x := 2*raw.length+2) (y := 1) copy enter

/-- The original-word copy adds linear cost to the polynomial chronological detector. -/
noncomputable def steinerUnaryOriginalLateThickMissReplayClock (height : ℕ) : Polynomial ℕ :=
  (steinerUnaryLateThickMissReplayClock height).comp (Polynomial.X+Polynomial.C 1)+Polynomial.C 2*Polynomial.X+Polynomial.C 4

set_option maxRecDepth 4096 in
/-- The native original-input detector returns the exact marks and preserved tape in polynomially many steps. -/
noncomputable def steinerUnaryOriginalLateThickMissReplayMachine_run {n : ℕ} (height : ℕ)
    (graph : List (Fin n × Fin n)) (tape : List Bool) (revealed : List (Fin n × Fin n)) (prior carry : RawThickWord) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream revealed
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let final := steinerUnaryLateThickMissReplayHalted height seed
      (steinerUnaryLateThickMissReplayMarks height graph tape revealed prior) carry
    RawThickRun (steinerUnaryOriginalLateThickMissReplayStart height raw queue prior carry)
      (steinerUnaryOriginalLateThickMissReplayHalted height raw final)
      ((steinerUnaryOriginalLateThickMissReplayClock height).eval (raw.length+queue.length)) := by
  intro raw queue seed final
  let first := steinerUnaryLateThickMissReplayReady height queue seed prior carry
  let time := steinerUnaryLateThickMissReplayTime height graph tape revealed
  have certified := steinerUnaryLateThickMissReplayMachine_run height graph tape revealed prior carry
  change EvalsToInTime (RawThickWorker height).step first (some final) time at certified
  have mounted := StackIndexEmbedding.mountedReturn_run rawThickMount rawThickTag .finish
    (rawThickTapes (fun _ => []) raw) (base := (RawThickWorker height).m)
    (host := rawThickProgram height) (fun _ => rfl) certified
  change RawThickRun (rawThickMounted height raw first) (rawThickMounted height raw final) time at mounted
  have seedShape : seed=steinerGraphSeedEarlyDivider::raw.reverse := by
    simp only [seed,steinerUnaryLateHubSeedPrefix,List.reverse_append,List.reverse_singleton,List.singleton_append]
    rfl
  have setup := rawThickInitialize height raw queue prior carry
  rw [← seedShape] at setup
  change RawThickRun (steinerUnaryOriginalLateThickMissReplayStart height raw queue prior carry) (rawThickMounted height raw first) _ at setup
  have halt : RawThickRun (rawThickMounted height raw final) (steinerUnaryOriginalLateThickMissReplayHalted height raw final) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    let done := rawThickMounted height raw final
    have returned : done.l=some RawThickLabel.finish :=
      rawThickTag.returningConfiguration_label_of_halt .finish final rfl
    change (done.l.map fun l => TM2.stepAux (rawThickProgram height l) done.var done.stk)=_
    rw [returned,rawThickMounted_tapes]
    rfl
  have length : seed.length+queue.length=raw.length+queue.length+1 := by
    rw [seedShape,List.length_cons,List.length_reverse]
    omega
  have bound := steinerUnaryLateThickMissReplayClock_covers height graph tape revealed
  change time≤(steinerUnaryLateThickMissReplayClock height).eval (seed.length+queue.length) at bound
  rw [length] at bound
  let done := rawThickThen (rawThickThen setup mounted) halt
  refine ⟨done.toEvalsTo,done.steps_le_m.trans ?_⟩
  simp only [steinerUnaryOriginalLateThickMissReplayClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_mul]
  change 2*raw.length+3+time+1≤(steinerUnaryLateThickMissReplayClock height).eval
    (raw.length+queue.length+1)+2*(raw.length+queue.length)+4
  omega

/-- Inspect the native indicator and preserved raw tapes after the chronological detector returns. -/
theorem steinerUnaryOriginalLateThickMissReplay_tapes {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) (revealed : List (Fin n × Fin n)) (prior carry : RawThickWord) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let markers := steinerUnaryLateThickMissReplayMarks height graph tape revealed prior
    let out := steinerUnaryOriginalLateThickMissReplayHalted height raw (steinerUnaryLateThickMissReplayHalted height seed markers carry)
    (out.stk 66).isEmpty=(prior.isEmpty && !steinerUnaryOriginalLateThickMisses height graph tape revealed) ∧
      out.stk 71=carry ∧ out.stk 72=raw ∧ out.stk 73=[] := by
  intro raw seed markers out
  change markers.isEmpty=_ ∧ _
  exact ⟨steinerUnaryLateThickMissReplayMarks_empty height graph tape revealed prior,rfl,rfl,rfl⟩

end OnlineReachabilityPreservers
