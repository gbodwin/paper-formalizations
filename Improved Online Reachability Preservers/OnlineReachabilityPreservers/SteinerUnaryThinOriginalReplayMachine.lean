import OnlineReachabilityPreservers.SteinerUnaryThinOriginalStartupFields
import OnlineReachabilityPreservers.SteinerUnaryThinQueueTraceMachine

/-! Mount the chronological thin worker on the actual graph-and-seed startup tapes. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinOriginalReplaySymbol := SteinerThinTraceSymbol
private abbrev ThinOriginalReplayWord := List ThinOriginalReplaySymbol
private abbrev ThinOriginalReplayStartupWord := List SteinerGraphSeedStartSymbol
private abbrev ThinOriginalReplayPorts := Fin (69+89)
private abbrev ThinOriginalReplayStartup (height : ℕ) := steinerUnaryThinOriginalStartupMachine height
private abbrev ThinOriginalReplayQueue := steinerUnaryThinQueueStepMachine
private instance : Fintype ThinOriginalReplaySymbol := ThinOriginalReplayQueue.Γk₀Fin
private instance : DecidableEq ThinOriginalReplaySymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool)))))
private instance : Fintype (ThinOriginalReplayStartup 0).Λ := (ThinOriginalReplayStartup 0).ΛFin
private instance : Fintype (ThinOriginalReplayStartup 0).σ := (ThinOriginalReplayStartup 0).σFin
private instance : Fintype ThinOriginalReplayQueue.Λ := ThinOriginalReplayQueue.ΛFin
private instance : Fintype ThinOriginalReplayQueue.σ := ThinOriginalReplayQueue.σFin

private inductive ThinOriginalReplayLabel where
  | startup (state : (ThinOriginalReplayStartup 0).Λ) | gate | reveal (state : ThinOriginalReplayQueue.Λ) | finish
  deriving Fintype

private abbrev ThinOriginalReplayRegister :=
  Option ThinOriginalReplaySymbol × (ThinOriginalReplayStartup 0).σ × ThinOriginalReplayQueue.σ
private abbrev ThinOriginalReplayCode :=
  StackMachineTag.Program ThinOriginalReplayPorts ThinOriginalReplaySymbol ThinOriginalReplayLabel ThinOriginalReplayRegister
private def thinOriginalReplayInitial : ThinOriginalReplayRegister :=
  (none,(ThinOriginalReplayStartup 0).initialState,ThinOriginalReplayQueue.initialState)
private def thinOriginalReplayStartupSlots : Fin 69 ↪ ThinOriginalReplayPorts := Fin.castAddEmb 89

private def thinOriginalReplayRoute : Equiv.Perm ThinOriginalReplayPorts :=
  let table := Equiv.swap (145 : ThinOriginalReplayPorts) 67
  let dimension := Equiv.swap (149 : ThinOriginalReplayPorts) 13
  let supply := Equiv.swap (150 : ThinOriginalReplayPorts) 14
  let arcs := Equiv.swap (151 : ThinOriginalReplayPorts) 63
  let keys := Equiv.swap (152 : ThinOriginalReplayPorts) 64
  let ceiling := Equiv.swap (153 : ThinOriginalReplayPorts) 65
  let factor := Equiv.swap (154 : ThinOriginalReplayPorts) 66
  let samples := Equiv.swap (155 : ThinOriginalReplayPorts) 9
  ((((((table.trans dimension).trans supply).trans arcs).trans keys).trans ceiling).trans factor).trans samples

/-- Mount the live shared words by tape index, leaving the reveal queue and records on separate tapes. -/
def steinerUnaryThinOriginalReplaySlots : Fin 89 ↪ ThinOriginalReplayPorts where
  toFun i := thinOriginalReplayRoute (Fin.natAdd 69 i)
  inj' _ _ same := (Fin.natAddEmb 69).injective (thinOriginalReplayRoute.injective same)

/-- The reveal worker's ordinary work tapes remain in its fresh upper bank. -/
theorem steinerUnaryThinOriginalReplaySlots_low (i : Fin 89) (work : i.val<76) :
    steinerUnaryThinOriginalReplaySlots i=Fin.natAdd 69 i := by
  have away (place : ThinOriginalReplayPorts) (region : place.val<69 ∨ 145≤place.val) :
      Fin.natAdd 69 i≠place := by
    intro same
    have values := congrArg (Fin.val : ThinOriginalReplayPorts→ℕ) same
    change 69+i.val=place.val at values
    omega
  change thinOriginalReplayRoute (Fin.natAdd 69 i)=_
  simp only [thinOriginalReplayRoute,Equiv.trans_apply,
    Equiv.swap_apply_of_ne_of_ne (away 145 (Or.inr (by decide))) (away 67 (Or.inl (by decide))),
    Equiv.swap_apply_of_ne_of_ne (away 149 (Or.inr (by decide))) (away 13 (Or.inl (by decide))),
    Equiv.swap_apply_of_ne_of_ne (away 150 (Or.inr (by decide))) (away 14 (Or.inl (by decide))),
    Equiv.swap_apply_of_ne_of_ne (away 151 (Or.inr (by decide))) (away 63 (Or.inl (by decide))),
    Equiv.swap_apply_of_ne_of_ne (away 152 (Or.inr (by decide))) (away 64 (Or.inl (by decide))),
    Equiv.swap_apply_of_ne_of_ne (away 153 (Or.inr (by decide))) (away 65 (Or.inl (by decide))),
    Equiv.swap_apply_of_ne_of_ne (away 154 (Or.inr (by decide))) (away 66 (Or.inl (by decide))),
    Equiv.swap_apply_of_ne_of_ne (away 155 (Or.inr (by decide))) (away 9 (Or.inl (by decide)))]

private def thinOriginalReplayStartupTag : StackMachineTag SteinerGraphSeedStartSymbol ThinOriginalReplaySymbol
    (ThinOriginalReplayStartup 0).Λ ThinOriginalReplayLabel (ThinOriginalReplayStartup 0).σ ThinOriginalReplayRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.elim (fun _ => none) some
  writeRegister startup := (none,startup,ThinOriginalReplayQueue.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .startup
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinOriginalReplayQueueTag : StackMachineTag ThinOriginalReplaySymbol ThinOriginalReplaySymbol
    ThinOriginalReplayQueue.Λ ThinOriginalReplayLabel ThinOriginalReplayQueue.σ ThinOriginalReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister queue := (none,(ThinOriginalReplayStartup 0).initialState,queue)
  readRegister := fun r => r.2.2
  writeLabel := .reveal
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinOriginalReplayEntry : ThinOriginalReplayLabel := .reveal ThinOriginalReplayQueue.main
private def thinOriginalReplayProgram (height : ℕ) : ThinOriginalReplayLabel → ThinOriginalReplayCode
  | .startup state => StackIndexEmbedding.statement thinOriginalReplayStartupSlots
      (thinOriginalReplayStartupTag.returningStatement .gate ((ThinOriginalReplayStartup height).m state))
  | .gate => peek 4 (fun _ current => (current,(ThinOriginalReplayStartup 0).initialState,ThinOriginalReplayQueue.initialState)) <|
      branch (fun r => decide (r.1=some (Sum.inr (steinerLateSeedStatusTag .ready))))
        (load (fun _ => thinOriginalReplayInitial) (goto fun _ => thinOriginalReplayEntry))
        (load (fun _ => thinOriginalReplayInitial) halt)
  | .reveal state => StackIndexEmbedding.statement steinerUnaryThinOriginalReplaySlots
      (thinOriginalReplayQueueTag.returningStatement .finish (ThinOriginalReplayQueue.m state))
  | .finish => load (fun _ => thinOriginalReplayInitial) halt

/-- Initialize and serve the native thin queue without constructing a sequence of complete packets in advance. -/
abbrev steinerUnaryThinOriginalReplayMachine (height : ℕ) : FinTM2 where
  K := ThinOriginalReplayPorts
  k₀ := 5
  k₁ := 146
  Γ _ := ThinOriginalReplaySymbol
  Λ := ThinOriginalReplayLabel
  σ := ThinOriginalReplayRegister
  main := .startup (ThinOriginalReplayStartup height).main
  initialState := thinOriginalReplayInitial
  m := thinOriginalReplayProgram height

private abbrev ThinOriginalReplayHost := steinerUnaryThinOriginalReplayMachine
private abbrev ThinOriginalReplayRun {height : ℕ} (first last : (ThinOriginalReplayHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (ThinOriginalReplayHost height).step first (some last) ticks

private def thinOriginalReplayHigh (queue records : ThinOriginalReplayWord) (i : Fin 89) : ThinOriginalReplayWord :=
  if i=88 then queue else if i=77 then records else []

/-- Tag the original startup alphabet and keep both additional streams separate. -/
def steinerUnaryThinOriginalReplayTapes (startup : Fin 69 → ThinOriginalReplayStartupWord)
    (queue records : ThinOriginalReplayWord) : ThinOriginalReplayPorts → ThinOriginalReplayWord :=
  Fin.addCases (fun i => (startup i).map Sum.inr) (thinOriginalReplayHigh queue records)

/-- Supply the same original graph-and-seed word together with the later reveal stream. -/
def steinerUnaryThinOriginalReplayStart (height : ℕ) (input : ThinOriginalReplayStartupWord)
    (queue records : ThinOriginalReplayWord) : (ThinOriginalReplayHost height).Cfg :=
  ⟨some (ThinOriginalReplayHost height).main,thinOriginalReplayInitial,
    steinerUnaryThinOriginalReplayTapes (steinerUnaryThinOriginalStartupStart height input).stk queue records⟩

private theorem thinOriginalReplayStartupInput (height : ℕ) (input : ThinOriginalReplayStartupWord)
    (port : Fin 69) :
    (steinerUnaryThinOriginalStartupStart height input).stk port=(if port.val=5 then input else []) := by
  refine Fin.addCases (m := 63) (n := 6) ?_ ?_ port
  · intro low
    refine Fin.addCases (m := 34) (n := 29) ?_ ?_ low
    · intro original
      change Fin.addCases (m := 63) (n := 6) (motive := fun _ => ThinOriginalReplayStartupWord)
        (fun port : Fin 63 => Fin.addCases (m := 34) (n := 29) (motive := fun _ => ThinOriginalReplayStartupWord)
          (fun i : Fin 34 => if i=5 then input else []) (fun _ => []) port)
        (fun _ => []) (Fin.castAdd 6 (Fin.castAdd 29 original))=(if original.val=5 then input else [])
      rw [Fin.addCases_left,Fin.addCases_left]
      have same : original=5 ↔ original.val=5 :=
        ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
      simp only [same]
    · intro new
      change Fin.addCases (m := 63) (n := 6) (motive := fun _ => ThinOriginalReplayStartupWord)
        (fun port : Fin 63 => Fin.addCases (m := 34) (n := 29) (motive := fun _ => ThinOriginalReplayStartupWord)
          (fun i : Fin 34 => if i=5 then input else []) (fun _ => []) port)
        (fun _ => []) (Fin.castAdd 6 (Fin.natAdd 34 new))=(if 34+new.val=5 then input else [])
      rw [Fin.addCases_left,Fin.addCases_right,ite_eq_right (by omega)]
  · intro new
    change Fin.addCases (m := 63) (n := 6) (motive := fun _ => ThinOriginalReplayStartupWord) _ (fun _ => [])
      (Fin.natAdd 63 new)=(if 63+new.val=5 then input else [])
    rw [Fin.addCases_right,ite_eq_right (by omega)]

/-- Only the original input, the reveal queue and the prior records are supplied at the start. -/
theorem steinerUnaryThinOriginalReplayStart_tapes (height : ℕ) (input : ThinOriginalReplayStartupWord)
    (queue records : ThinOriginalReplayWord) (port : ThinOriginalReplayPorts) :
    (steinerUnaryThinOriginalReplayStart height input queue records).stk port=
      (if port.val=5 then input.map Sum.inr else if port.val=157 then queue else if port.val=146 then records else []) := by
  refine Fin.addCases (m := 69) (n := 89) ?_ ?_ port
  · intro i
    change steinerUnaryThinOriginalReplayTapes (steinerUnaryThinOriginalStartupStart height input).stk queue records
      (Fin.castAdd 89 i)=(if i.val=5 then input.map Sum.inr else if i.val=157 then queue else if i.val=146 then records else [])
    simp only [steinerUnaryThinOriginalReplayTapes,Fin.addCases_left,thinOriginalReplayStartupInput,
      ite_eq_right (show i.val≠157 by omega),ite_eq_right (show i.val≠146 by omega)]
    split_ifs <;> rfl
  · intro i
    change steinerUnaryThinOriginalReplayTapes (steinerUnaryThinOriginalStartupStart height input).stk queue records
      (Fin.natAdd 69 i)=(if 69+i.val=5 then input.map Sum.inr else if 69+i.val=157 then queue else if 69+i.val=146 then records else [])
    simp only [steinerUnaryThinOriginalReplayTapes,Fin.addCases_right,thinOriginalReplayHigh,ite_eq_right (show 69+i.val≠5 by omega)]
    have pending : i=88 ↔ 69+i.val=157 :=
      ⟨fun h => by subst i; rfl,fun h => Fin.ext (by change i.val=88; omega)⟩
    have saved : i=77 ↔ 69+i.val=146 :=
      ⟨fun h => by subst i; rfl,fun h => Fin.ext (by change i.val=77; omega)⟩
    simp only [pending,saved]

/-- A failed seed leaves the reveal stream and saved records untouched. -/
def steinerUnaryThinOriginalReplayFailed (height : ℕ) (startup : (ThinOriginalReplayStartup height).Cfg)
    (queue records : ThinOriginalReplayWord) : (ThinOriginalReplayHost height).Cfg :=
  ⟨none,thinOriginalReplayInitial,steinerUnaryThinOriginalReplayTapes startup.stk queue records⟩

/-- Retain the inactive startup tapes alongside the final live reveal state. -/
noncomputable def steinerUnaryThinOriginalReplayHalted (height : ℕ) (startup : (ThinOriginalReplayStartup height).Cfg)
    (queue records : ThinOriginalReplayWord) (last : ThinOriginalReplayQueue.Cfg) : (ThinOriginalReplayHost height).Cfg :=
  ⟨none,thinOriginalReplayInitial,StackIndexEmbedding.tapesAt steinerUnaryThinOriginalReplaySlots last.stk
    (steinerUnaryThinOriginalReplayTapes startup.stk queue records)⟩

theorem steinerUnaryThinOriginalReplayHalted_tape (height : ℕ) (startup : (ThinOriginalReplayStartup height).Cfg)
    (queue records : ThinOriginalReplayWord) (last : ThinOriginalReplayQueue.Cfg) (i : Fin 89) :
    (steinerUnaryThinOriginalReplayHalted height startup queue records last).stk
      (steinerUnaryThinOriginalReplaySlots i)=last.stk i :=
  StackIndexEmbedding.tapesAt_image _ _ _ i

private def thinOriginalReplayThen {height : ℕ} {first middle last : (ThinOriginalReplayHost height).Cfg} {x y : ℕ}
    (before : ThinOriginalReplayRun first middle x) (after : ThinOriginalReplayRun middle last y) :
    ThinOriginalReplayRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinOriginalReplayStartupMounted (height : ℕ) (queue records : ThinOriginalReplayWord)
    (startup : (ThinOriginalReplayStartup height).Cfg) : (ThinOriginalReplayHost height).Cfg :=
  StackIndexEmbedding.mountedReturn thinOriginalReplayStartupSlots thinOriginalReplayStartupTag .gate
    (steinerUnaryThinOriginalReplayTapes (fun _ => []) queue records) startup

private theorem thinOriginalReplayStartupMounted_tapes (height : ℕ) (queue records : ThinOriginalReplayWord)
    (startup : (ThinOriginalReplayStartup height).Cfg) :
    (thinOriginalReplayStartupMounted height queue records startup).stk=
      steinerUnaryThinOriginalReplayTapes startup.stk queue records := by
  let outside := steinerUnaryThinOriginalReplayTapes (fun _ => []) queue records
  change StackIndexEmbedding.tapesAt thinOriginalReplayStartupSlots (fun i => (startup.stk i).map Sum.inr) outside=_
  funext port
  refine Fin.addCases ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinOriginalReplayStartupSlots (fun i => (startup.stk i).map Sum.inr)
      outside (thinOriginalReplayStartupSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [steinerUnaryThinOriginalReplayTapes,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [outside,steinerUnaryThinOriginalReplayTapes,Fin.addCases_right]
    · intro child same
      have values := congrArg (Fin.val : ThinOriginalReplayPorts→ℕ) same
      change child.val=69+i.val at values
      omega

private noncomputable def thinOriginalReplayQueueMounted (height : ℕ) (tapes : ThinOriginalReplayPorts → ThinOriginalReplayWord)
    (state : ThinOriginalReplayQueue.Cfg) : (ThinOriginalReplayHost height).Cfg :=
  StackIndexEmbedding.mountedReturn steinerUnaryThinOriginalReplaySlots thinOriginalReplayQueueTag .finish tapes state

private theorem thinOriginalReplayQueueMounted_tapes (height : ℕ) (tapes : ThinOriginalReplayPorts → ThinOriginalReplayWord)
    (state : ThinOriginalReplayQueue.Cfg) :
    (thinOriginalReplayQueueMounted height tapes state).stk=
      StackIndexEmbedding.tapesAt steinerUnaryThinOriginalReplaySlots state.stk tapes := by
  change StackIndexEmbedding.tapesAt steinerUnaryThinOriginalReplaySlots (fun i => (state.stk i).map id) tapes=_
  simp only [List.map_id]

private noncomputable def thinOriginalReplayStartupRun (height : ℕ) (input : ThinOriginalReplayStartupWord)
    (queue records : ThinOriginalReplayWord) {startup : (ThinOriginalReplayStartup height).Cfg}
    (run : EvalsToInTime (ThinOriginalReplayStartup height).step (steinerUnaryThinOriginalStartupStart height input)
      (some startup) ((steinerUnaryThinOriginalStartupClock height).eval input.length)) :
    ThinOriginalReplayRun (steinerUnaryThinOriginalReplayStart height input queue records)
      (thinOriginalReplayStartupMounted height queue records startup) ((steinerUnaryThinOriginalStartupClock height).eval input.length) := by
  have child := StackIndexEmbedding.mountedReturn_run thinOriginalReplayStartupSlots thinOriginalReplayStartupTag .gate
    (steinerUnaryThinOriginalReplayTapes (fun _ => []) queue records)
    (base := (ThinOriginalReplayStartup height).m) (host := thinOriginalReplayProgram height) (fun _ => rfl) run
  let first := steinerUnaryThinOriginalStartupStart height input
  change ThinOriginalReplayRun (thinOriginalReplayStartupMounted height queue records first)
    (thinOriginalReplayStartupMounted height queue records startup) _ at child
  have start : thinOriginalReplayStartupMounted height queue records first=steinerUnaryThinOriginalReplayStart height input queue records :=
    congrArg (TM2.Cfg.mk (some (ThinOriginalReplayHost height).main) thinOriginalReplayInitial)
      (thinOriginalReplayStartupMounted_tapes height queue records first)
  rw [start] at child
  exact child

private def thinOriginalReplayGate (height : ℕ) (startup : (ThinOriginalReplayStartup height).Cfg)
    (queue records : ThinOriginalReplayWord) (ended : startup.l=none) :
    let tapes := steinerUnaryThinOriginalReplayTapes startup.stk queue records
    ThinOriginalReplayRun (thinOriginalReplayStartupMounted height queue records startup)
      ⟨if (tapes 4).head?=some (Sum.inr (steinerLateSeedStatusTag .ready)) then some thinOriginalReplayEntry else none,
        thinOriginalReplayInitial,tapes⟩ 1 := by
  intro tapes
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have label : (thinOriginalReplayStartupMounted height queue records startup).l=some ThinOriginalReplayLabel.gate :=
    thinOriginalReplayStartupTag.returningConfiguration_label_of_halt .gate startup ended
  change ((thinOriginalReplayStartupMounted height queue records startup).l.map fun l => TM2.stepAux (thinOriginalReplayProgram height l)
    (thinOriginalReplayStartupMounted height queue records startup).var
    (thinOriginalReplayStartupMounted height queue records startup).stk) = _
  rw [label,thinOriginalReplayStartupMounted_tapes]
  change some (TM2.stepAux (thinOriginalReplayProgram height .gate) _ tapes) = _
  simp only [thinOriginalReplayProgram,TM2.stepAux]
  split_ifs with accepted
  · simp only [accepted,decide_true,Bool.cond_true]
    rfl
  · simp only [accepted,decide_false,Bool.cond_false]
    rfl

/-- Transfer an actual startup result to an exactly matching native reveal boundary. -/
noncomputable def steinerUnaryThinOriginalReplayMachine_accept (height : ℕ) (input : ThinOriginalReplayStartupWord)
    (startup : (ThinOriginalReplayStartup height).Cfg) (queue records : ThinOriginalReplayWord)
    (ended : startup.l=none) (status : startup.stk 4=[steinerLateSeedStatusTag .ready])
    (first last : ThinOriginalReplayQueue.Cfg)
    (firstLabel : first.l=some ThinOriginalReplayQueue.main) (firstReg : first.var=ThinOriginalReplayQueue.initialState)
    (lastLabel : last.l=none) (work : ℕ)
    (owns : ∀ port, first.stk port=steinerUnaryThinOriginalReplayTapes startup.stk queue records
      (steinerUnaryThinOriginalReplaySlots port))
    (init : EvalsToInTime (ThinOriginalReplayStartup height).step (steinerUnaryThinOriginalStartupStart height input)
      (some startup) ((steinerUnaryThinOriginalStartupClock height).eval input.length))
    (serve : EvalsToInTime ThinOriginalReplayQueue.step first (some last) work) :
    ThinOriginalReplayRun (steinerUnaryThinOriginalReplayStart height input queue records)
      (steinerUnaryThinOriginalReplayHalted height startup queue records last)
      ((steinerUnaryThinOriginalStartupClock height).eval input.length+work+2) := by
  let tapes := steinerUnaryThinOriginalReplayTapes startup.stk queue records
  have seed := thinOriginalReplayStartupRun height input queue records init
  have initial : thinOriginalReplayQueueMounted height tapes first=⟨some thinOriginalReplayEntry,thinOriginalReplayInitial,tapes⟩ := by
    have same : StackIndexEmbedding.tapesAt steinerUnaryThinOriginalReplaySlots first.stk tapes=tapes := by
      funext port
      by_cases shared : ∃ i, steinerUnaryThinOriginalReplaySlots i=port
      · obtain ⟨i,rfl⟩ := shared
        rw [StackIndexEmbedding.tapesAt_image,owns]
      · exact StackIndexEmbedding.tapesAt_extra _ _ _ (fun i equal => shared ⟨i,equal⟩)
    change (⟨some ((first.l.map ThinOriginalReplayLabel.reveal).getD .finish),thinOriginalReplayQueueTag.writeRegister first.var,_⟩ :
      (ThinOriginalReplayHost height).Cfg)=_
    rw [firstLabel,firstReg]
    exact congrArg (TM2.Cfg.mk (some thinOriginalReplayEntry) thinOriginalReplayInitial)
      ((thinOriginalReplayQueueMounted_tapes height tapes first).trans same)
  have gate : ThinOriginalReplayRun (thinOriginalReplayStartupMounted height queue records startup)
      (thinOriginalReplayQueueMounted height tapes first) 1 := by
    have accepted : (tapes 4).head?=some (Sum.inr (steinerLateSeedStatusTag .ready)) := by
      change ((startup.stk 4).map Sum.inr).head?=_
      rw [status]
      rfl
    have pass := thinOriginalReplayGate height startup queue records ended
    change ThinOriginalReplayRun _ ⟨if (tapes 4).head?=some (Sum.inr (steinerLateSeedStatusTag .ready)) then
      some thinOriginalReplayEntry else none,thinOriginalReplayInitial,tapes⟩ _ at pass
    simp only [ite_eq_left accepted] at pass
    rw [initial]
    exact pass
  have native := StackIndexEmbedding.mountedReturn_run steinerUnaryThinOriginalReplaySlots thinOriginalReplayQueueTag .finish tapes
    (base := ThinOriginalReplayQueue.m) (host := thinOriginalReplayProgram height) (fun _ => rfl) serve
  let out := thinOriginalReplayQueueMounted height tapes last
  change ThinOriginalReplayRun (thinOriginalReplayQueueMounted height tapes first) out work at native
  have halt : ThinOriginalReplayRun out (steinerUnaryThinOriginalReplayHalted height startup queue records last) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have label : out.l=some ThinOriginalReplayLabel.finish :=
      thinOriginalReplayQueueTag.returningConfiguration_label_of_halt .finish last lastLabel
    change (out.l.map fun l => TM2.stepAux (thinOriginalReplayProgram height l) out.var out.stk)=_
    rw [label,thinOriginalReplayQueueMounted_tapes]
    rfl
  have all := thinOriginalReplayThen (thinOriginalReplayThen (thinOriginalReplayThen seed gate) native) halt
  have time : (steinerUnaryThinOriginalStartupClock height).eval input.length+1+work+1=
      (steinerUnaryThinOriginalStartupClock height).eval input.length+work+2 := by omega
  simpa only [time] using all

/-- A rejected seed reply halts before entering the reveal worker. -/
noncomputable def steinerUnaryThinOriginalReplayMachine_reject (height : ℕ) (input : ThinOriginalReplayStartupWord)
    (startup : (ThinOriginalReplayStartup height).Cfg) (queue records : ThinOriginalReplayWord)
    (ended : startup.l=none) (rejected : (startup.stk 4).head?≠some (steinerLateSeedStatusTag .ready))
    (init : EvalsToInTime (ThinOriginalReplayStartup height).step (steinerUnaryThinOriginalStartupStart height input)
      (some startup) ((steinerUnaryThinOriginalStartupClock height).eval input.length)) :
    ThinOriginalReplayRun (steinerUnaryThinOriginalReplayStart height input queue records)
      (steinerUnaryThinOriginalReplayFailed height startup queue records) ((steinerUnaryThinOriginalStartupClock height).eval input.length+1) := by
  let tapes := steinerUnaryThinOriginalReplayTapes startup.stk queue records
  have no : (tapes 4).head?≠some (Sum.inr (steinerLateSeedStatusTag .ready)) := by
    change ((startup.stk 4).map Sum.inr).head?≠_
    rw [List.head?_map]
    cases picked : (startup.stk 4).head? with
    | none => simp
    | some symbol =>
      intro same
      exact rejected (picked.trans (congrArg some (Sum.inr.inj (Option.some.inj same))))
  have gate := thinOriginalReplayGate height startup queue records ended
  change ThinOriginalReplayRun _ ⟨if (tapes 4).head?=some (Sum.inr (steinerLateSeedStatusTag .ready)) then
    some thinOriginalReplayEntry else none,thinOriginalReplayInitial,tapes⟩ _ at gate
  simp only [ite_eq_right no] at gate
  exact thinOriginalReplayThen (thinOriginalReplayStartupRun height input queue records init) gate

end OnlineReachabilityPreservers
