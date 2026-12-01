import OnlineReachabilityPreservers.SteinerUnaryOriginalPrefixPhasesMachine
import OnlineReachabilityPreservers.SteinerUnaryOriginalPrefixGraphSelection

/-! A native computation from the original graph and one revealed prefix to a single graph word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev PrefixMachinePhase (height : ℕ) := steinerUnaryOriginalPrefixPhasesMachine height
private abbrev PrefixMachineSelect := steinerUnaryOriginalPrefixGraphSelectionMachine
private abbrev PrefixMachineInput := SteinerForestScheduledLegEndpointSymbol
private abbrev PrefixMachineSymbol := PrefixMachineInput ⊕ SteinerThinTraceSymbol
private abbrev PrefixMachineWord := List PrefixMachineSymbol
private abbrev PrefixMachinePorts := Fin (1285+3)
private abbrev PrefixMachineTapes := PrefixMachinePorts → PrefixMachineWord
private instance : Fintype PrefixMachineSymbol := (PrefixMachinePhase 0).Γk₀Fin
private instance : Fintype (PrefixMachinePhase 0).Λ := (PrefixMachinePhase 0).ΛFin
private instance : Fintype (PrefixMachinePhase 0).σ := (PrefixMachinePhase 0).σFin
private instance : Fintype PrefixMachineSelect.Λ := PrefixMachineSelect.ΛFin
private instance : Fintype PrefixMachineSelect.σ := PrefixMachineSelect.σFin

private inductive PrefixMachineLabel where
  | phase (stage : (PrefixMachinePhase 0).Λ)
  | select (stage : PrefixMachineSelect.Λ)
  | finish
  deriving Fintype

private abbrev PrefixMachineRegister := (PrefixMachinePhase 0).σ × PrefixMachineSelect.σ
private abbrev PrefixMachineCode := StackMachineTag.Program PrefixMachinePorts PrefixMachineSymbol PrefixMachineLabel PrefixMachineRegister
private def prefixMachineInitial : PrefixMachineRegister := ((PrefixMachinePhase 0).initialState,PrefixMachineSelect.initialState)
private def prefixMachinePhaseSlots : Fin 1285 ↪ PrefixMachinePorts := Fin.castAddEmb 3

-- The six phase outputs stay in place. Only the two scratch tapes and the final graph are new.
private def prefixMachineSelectSlots : Fin 9 ↪ PrefixMachinePorts where
  toFun := ![1126,203,122,126,922,1282,1285,1286,1287]
  inj' := by
    intro i j equal
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private def prefixMachinePhaseTag : StackMachineTag PrefixMachineSymbol PrefixMachineSymbol (PrefixMachinePhase 0).Λ
    PrefixMachineLabel (PrefixMachinePhase 0).σ PrefixMachineRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,prefixMachineInitial.2)
  readRegister := Prod.fst
  writeLabel := .phase
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def prefixMachineSelectTag : StackMachineTag PrefixMachineSymbol PrefixMachineSymbol PrefixMachineSelect.Λ
    PrefixMachineLabel PrefixMachineSelect.σ PrefixMachineRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (prefixMachineInitial.1,r)
  readRegister := Prod.snd
  writeLabel := .select
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def prefixMachineProgram (height : ℕ) : PrefixMachineLabel → PrefixMachineCode
  | .phase stage => StackIndexEmbedding.statement prefixMachinePhaseSlots
      (prefixMachinePhaseTag.returningStatement (.select PrefixMachineSelect.main) ((PrefixMachinePhase height).m stage))
  | .select stage => StackIndexEmbedding.statement prefixMachineSelectSlots
      (prefixMachineSelectTag.returningStatement .finish (PrefixMachineSelect.m stage))
  | .finish => TM2.Stmt.halt

/-- Execute the early and late phases on the revealed prefix and emit their selected purchase graph. -/
abbrev steinerUnaryOriginalPrefixMachine (height : ℕ) : FinTM2 where
  K := PrefixMachinePorts
  k₀ := 0
  k₁ := 1287
  Γ _ := PrefixMachineSymbol
  Λ := PrefixMachineLabel
  σ := PrefixMachineRegister
  main := .phase (PrefixMachinePhase height).main
  initialState := prefixMachineInitial
  m := prefixMachineProgram height

private abbrev PrefixMachineHost := steinerUnaryOriginalPrefixMachine
private abbrev PrefixMachineRun {height : ℕ} (first last : (PrefixMachineHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (PrefixMachineHost height).step first (some last) ticks

private def prefixMachineLift (tapes : Fin 1285 → PrefixMachineWord) : PrefixMachineTapes :=
  fun i => Fin.addCases (m := 1285) (n := 3) (motive := fun _ => PrefixMachineWord) tapes (fun _ => []) i

private def prefixMachineCfg (height : ℕ) (label : Option PrefixMachineLabel) (tapes : PrefixMachineTapes) :
    (PrefixMachineHost height).Cfg := ⟨label,prefixMachineInitial,tapes⟩

/-- Supply only the original graph, finite seed, and requests revealed so far. -/
def steinerUnaryOriginalPrefixMachineStart (height : ℕ) (input : List PrefixMachineInput) :
    (PrefixMachineHost height).Cfg := initList (PrefixMachineHost height) (input.map Sum.inl)

/-- The final graph word is selected using the status and purchases returned by the phase program. -/
noncomputable def steinerUnaryOriginalPrefixMachineOutput {n : ℕ} (height : ℕ)
    (graph revealed : List (Fin n × Fin n)) (tape : List Bool) : PrefixMachineWord :=
  let out := steinerUnaryOriginalPrefixPhasesHalted height graph revealed tape
  steinerOriginalPrefixGraphSelectedWord (out.stk 1126) (out.stk 203) (steinerOriginalPrefixGraphOriginalWord graph)
    (out.stk 126) (out.stk 922) (out.stk 1282)

private def prefixMachineSuffix (tape : List Bool) : PrefixMachineWord :=
  tape.map (fun bit => Sum.inr (Sum.inr (steinerGraphSeedWordSymbol (some bit))))

private def prefixMachineSelectorStart (tapes : Fin 1285 → PrefixMachineWord) : PrefixMachineSelect.Cfg :=
  steinerUnaryOriginalPrefixGraphSelectionStart (tapes 1126) (tapes 203) (tapes 122) (tapes 126) (tapes 922) (tapes 1282)

private def prefixMachineSelectorHalted (tapes : Fin 1285 → PrefixMachineWord) (suffix out : PrefixMachineWord) :
    PrefixMachineSelect.Cfg :=
  steinerUnaryOriginalPrefixGraphSelectionHalted (tapes 1126) (tapes 203)
    (steinerOriginalPrefixGraphSelectedRaw (tapes 1126) (tapes 203) (tapes 122) suffix)
    (tapes 126) (tapes 922) (tapes 1282) out

/-- The output tape contains one graph representation. Other ports retain the phase state and any unconsumed seed bytes. -/
noncomputable def steinerUnaryOriginalPrefixMachineHalted {n : ℕ} (height : ℕ)
    (graph revealed : List (Fin n × Fin n)) (tape : List Bool) : (PrefixMachineHost height).Cfg :=
  let phase := steinerUnaryOriginalPrefixPhasesHalted height graph revealed tape
  let word := steinerUnaryOriginalPrefixMachineOutput height graph revealed tape
  let chosen := prefixMachineSelectorHalted phase.stk (prefixMachineSuffix tape) word
  prefixMachineCfg height none (StackIndexEmbedding.tapesAt prefixMachineSelectSlots chosen.stk (prefixMachineLift phase.stk))

private def prefixMachineThen {height : ℕ} {first middle last : (PrefixMachineHost height).Cfg} {a b : ℕ}
    (firstRun : PrefixMachineRun first middle a) (rest : PrefixMachineRun middle last b) :
    PrefixMachineRun first last (a+b) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ firstRun rest

private theorem prefixMachinePhaseChart (tapes : Fin 1285 → PrefixMachineWord) :
    StackIndexEmbedding.tapesAt prefixMachinePhaseSlots tapes (fun _ => [])=prefixMachineLift tapes := by
  funext p
  refine Fin.addCases (m := 1285) (n := 3) ?_ ?_ p
  · intro i
    change StackIndexEmbedding.tapesAt prefixMachinePhaseSlots tapes (fun _ => []) (prefixMachinePhaseSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [prefixMachineLift,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [prefixMachineLift,Fin.addCases_right]
    · intro j equal
      have values := congrArg (Fin.val : PrefixMachinePorts → ℕ) equal
      change j.val=1285+i.val at values
      omega

private theorem prefixMachineStartChart (height : ℕ) (input : List PrefixMachineInput) :
    prefixMachineLift (steinerUnaryOriginalPrefixPhasesStart height input).stk=
      (steinerUnaryOriginalPrefixMachineStart height input).stk := by
  funext p
  refine Fin.addCases (m := 1285) (n := 3) ?_ ?_ p
  · intro i
    by_cases zero : i=0
    · subst i
      rfl
    · have away : Fin.castAdd 3 i≠(0 : PrefixMachinePorts) :=
        fun eq => zero (Fin.ext (congrArg (Fin.val : PrefixMachinePorts → ℕ) eq))
      simp only [prefixMachineLift,Fin.addCases_left,steinerUnaryOriginalPrefixPhasesStart,
        steinerUnaryOriginalPrefixMachineStart,initList,dite_eq_right zero,dite_eq_right away]
  · intro i
    have away : Fin.natAdd 1285 i≠(0 : PrefixMachinePorts) := by
      intro equal
      have values := congrArg (Fin.val : PrefixMachinePorts → ℕ) equal
      change 1285+i.val=0 at values
      omega
    simp only [prefixMachineLift,Fin.addCases_right,steinerUnaryOriginalPrefixMachineStart,initList,dite_eq_right away]

private theorem prefixMachineSelectChart (tapes : Fin 1285 → PrefixMachineWord) :
    StackIndexEmbedding.tapesAt prefixMachineSelectSlots (prefixMachineSelectorStart tapes).stk (prefixMachineLift tapes)=
      prefixMachineLift tapes := by
  funext p
  by_cases used : ∃ i,prefixMachineSelectSlots i=p
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> rfl
  · exact StackIndexEmbedding.tapesAt_extra _ _ _ (fun i eq => used ⟨i,eq⟩)

set_option maxRecDepth 4096 in
private noncomputable def prefixMachineMountPhases (height : ℕ) (input : List PrefixMachineInput)
    (phase : (PrefixMachinePhase height).Cfg) (bound : ℕ)
    (run : EvalsToInTime (PrefixMachinePhase height).step (steinerUnaryOriginalPrefixPhasesStart height input)
      (some phase) bound)
    (label : phase.l=none) (register : phase.var=(PrefixMachinePhase height).initialState) :
    PrefixMachineRun (steinerUnaryOriginalPrefixMachineStart height input)
      (prefixMachineCfg height (some (.select PrefixMachineSelect.main)) (prefixMachineLift phase.stk)) bound := by
  let start := steinerUnaryOriginalPrefixPhasesStart height input
  let next := PrefixMachineLabel.select PrefixMachineSelect.main
  let mount := StackIndexEmbedding.mountedReturn prefixMachinePhaseSlots prefixMachinePhaseTag next (fun _ => [])
  have mounted := StackIndexEmbedding.mountedReturn_run prefixMachinePhaseSlots prefixMachinePhaseTag next (fun _ => [])
    (base := (PrefixMachinePhase height).m) (host := prefixMachineProgram height) (fun _ => rfl) run
  change PrefixMachineRun (mount start) (mount phase) bound at mounted
  have enter : mount start=steinerUnaryOriginalPrefixMachineStart height input := by
    apply congrArg (fun t : PrefixMachineTapes =>
      (⟨some (.phase (PrefixMachinePhase height).main),prefixMachineInitial,t⟩ : (PrefixMachineHost height).Cfg))
    change StackIndexEmbedding.tapesAt prefixMachinePhaseSlots (fun i => (start.stk i).map id) (fun _ => [])=
      (steinerUnaryOriginalPrefixMachineStart height input).stk
    simp only [List.map_id]
    exact (prefixMachinePhaseChart start.stk).trans (prefixMachineStartChart height input)
  have exitLabel : (mount phase).l=some next :=
    prefixMachinePhaseTag.returningConfiguration_label_of_halt next phase label
  have exitRegister : (mount phase).var=prefixMachineInitial := by
    change prefixMachinePhaseTag.writeRegister phase.var=_
    rw [register]
    rfl
  have exit : mount phase=prefixMachineCfg height (some next) (prefixMachineLift phase.stk) := by
    change (⟨(mount phase).l,(mount phase).var,(mount phase).stk⟩ : (PrefixMachineHost height).Cfg)=_
    rw [exitLabel,exitRegister]
    apply congrArg (prefixMachineCfg height (some next))
    change StackIndexEmbedding.tapesAt prefixMachinePhaseSlots (fun i => (phase.stk i).map id) (fun _ => [])=_
    simp only [List.map_id]
    exact prefixMachinePhaseChart phase.stk
  rwa [enter,exit] at mounted

set_option maxRecDepth 4096 in
private noncomputable def prefixMachineMountSelection (height : ℕ)
    (tapes : Fin 1285 → PrefixMachineWord) (suffix word : PrefixMachineWord) (bound : ℕ)
    (run : EvalsToInTime PrefixMachineSelect.step (prefixMachineSelectorStart tapes)
      (some (prefixMachineSelectorHalted tapes suffix word)) bound) :
    let done := prefixMachineSelectorHalted tapes suffix word
    PrefixMachineRun (prefixMachineCfg height (some (.select PrefixMachineSelect.main)) (prefixMachineLift tapes))
      (prefixMachineCfg height none (StackIndexEmbedding.tapesAt prefixMachineSelectSlots done.stk (prefixMachineLift tapes)))
      (bound+1) := by
  intro done
  let start := prefixMachineSelectorStart tapes
  let live := prefixMachineLift tapes
  let mount := StackIndexEmbedding.mountedReturn prefixMachineSelectSlots prefixMachineSelectTag .finish live
  have mounted := StackIndexEmbedding.mountedReturn_run prefixMachineSelectSlots prefixMachineSelectTag .finish live
    (base := PrefixMachineSelect.m) (host := prefixMachineProgram height) (fun _ => rfl) run
  change PrefixMachineRun (mount start) (mount done) bound at mounted
  have enter : mount start=prefixMachineCfg height (some (.select PrefixMachineSelect.main)) live := by
    apply congrArg (prefixMachineCfg height (some (.select PrefixMachineSelect.main)))
    change StackIndexEmbedding.tapesAt prefixMachineSelectSlots (fun i => (start.stk i).map id) live=live
    simp only [List.map_id]
    exact prefixMachineSelectChart tapes
  have finished : PrefixMachineRun (mount done)
      (prefixMachineCfg height none (StackIndexEmbedding.tapesAt prefixMachineSelectSlots done.stk live)) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change (some (TM2.stepAux (prefixMachineProgram height .finish) prefixMachineInitial (mount done).stk) :
      Option (PrefixMachineHost height).Cfg)=_
    apply congrArg some
    apply congrArg (prefixMachineCfg height none)
    change StackIndexEmbedding.tapesAt prefixMachineSelectSlots (fun i => (done.stk i).map id) live=_
    simp only [List.map_id]
  rw [enter] at mounted
  exact prefixMachineThen mounted finished

private noncomputable def prefixMachineSelectionRun {n : ℕ} (height : ℕ)
    (graph revealed : List (Fin n × Fin n)) (tape : List Bool) :
    let actual := (steinerUnaryOriginalPrefixPhasesHalted height graph revealed tape).stk
    let chosen := steinerUnaryOriginalPrefixMachineHalted height graph revealed tape
    PrefixMachineRun (prefixMachineCfg height (some (.select PrefixMachineSelect.main)) (prefixMachineLift actual))
      chosen (3*((actual 122).length+(actual 126).length+(actual 922).length+(actual 1282).length)+12) := by
  intro actual chosen
  let word := steinerUnaryOriginalPrefixMachineOutput height graph revealed tape
  let suffix := prefixMachineSuffix tape
  have raw := (steinerUnaryOriginalPrefixPhasesHalted_inputs height graph revealed tape).1
  change actual 122=_ at raw
  have selector := steinerUnaryOriginalPrefixGraphSelectionRun_original graph tape (actual 1126) (actual 203)
    (actual 126) (actual 922) (actual 1282)
  rw [← raw] at selector
  have mounted := prefixMachineMountSelection height actual suffix word _ selector
  change PrefixMachineRun
    (prefixMachineCfg height (some (.select PrefixMachineSelect.main)) (prefixMachineLift actual)) chosen _ at mounted
  simpa only [Nat.add_assoc] using mounted

/-- Affine graph serialization overhead is charged to the native phase program's tape-writing bound. -/
noncomputable def steinerUnaryOriginalPrefixMachineClock (height : ℕ) : Polynomial ℕ :=
  let phases := steinerUnaryOriginalPrefixPhasesClock height
  let writes := steinerFinTM2PushBound (PrefixMachinePhase height)
  phases+Polynomial.C 12*(Polynomial.C writes*phases)+Polynomial.C 12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- For every finite seed and revealed prefix, the actual native machine returns the graph in polynomial time. -/
noncomputable def steinerUnaryOriginalPrefixMachine_run {n : ℕ} (height : ℕ)
    (graph revealed : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerForestOriginalReplayContextSetup graph tape revealed
    PrefixMachineRun (steinerUnaryOriginalPrefixMachineStart height input)
      (steinerUnaryOriginalPrefixMachineHalted height graph revealed tape)
      ((steinerUnaryOriginalPrefixMachineClock height).eval input.length) := by
  intro input
  let phase := steinerUnaryOriginalPrefixPhasesHalted height graph revealed tape
  let P := steinerUnaryOriginalPrefixPhasesClock height
  let budget := P.eval input.length
  let writes := steinerFinTM2PushBound (PrefixMachinePhase height)
  have phaseRun := steinerUnaryOriginalPrefixPhasesMachine_run height graph revealed tape
  have early := prefixMachineMountPhases height input phase budget phaseRun rfl rfl
  have selected := prefixMachineSelectionRun height graph revealed tape
  have finished := prefixMachineThen early selected
  have occupied (p : Fin 1285) (away : p≠0) : (phase.stk p).length≤writes*budget := by
    have limit := steinerFinTM2FrameLength_le (PrefixMachinePhase height) phaseRun p
    have empty : (steinerUnaryOriginalPrefixPhasesStart height input).stk p=[] := by
      simp only [steinerUnaryOriginalPrefixPhasesStart,initList,dite_eq_right away]
    change (phase.stk p).length≤((steinerUnaryOriginalPrefixPhasesStart height input).stk p).length+writes*budget at limit
    rw [empty,List.length_nil,zero_add] at limit
    exact limit
  have raw := occupied 122 (by decide)
  have initial := occupied 126 (by decide)
  have hubs := occupied 922 (by decide)
  have thin := occupied 1282 (by decide)
  have cost : budget+(3*((phase.stk 122).length+(phase.stk 126).length+(phase.stk 922).length+(phase.stk 1282).length)+12) ≤
      (steinerUnaryOriginalPrefixMachineClock height).eval input.length := by
    simp only [steinerUnaryOriginalPrefixMachineClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    change _≤budget+12*(writes*budget)+12
    omega
  exact ⟨finished.toEvalsTo,finished.steps_le_m.trans cost⟩

/-- The single designated output port returns the selected graph word. -/
theorem steinerUnaryOriginalPrefixMachineHalted_output {n : ℕ} (height : ℕ)
    (graph revealed : List (Fin n × Fin n)) (tape : List Bool) :
    (steinerUnaryOriginalPrefixMachineHalted height graph revealed tape).stk 1287=
      steinerUnaryOriginalPrefixMachineOutput height graph revealed tape := by
  let phase := steinerUnaryOriginalPrefixPhasesHalted height graph revealed tape
  let word := steinerUnaryOriginalPrefixMachineOutput height graph revealed tape
  let chosen := prefixMachineSelectorHalted phase.stk (prefixMachineSuffix tape) word
  change StackIndexEmbedding.tapesAt prefixMachineSelectSlots chosen.stk (prefixMachineLift phase.stk)
    (prefixMachineSelectSlots 8)=word
  rw [StackIndexEmbedding.tapesAt_image]
  rfl

end OnlineReachabilityPreservers
