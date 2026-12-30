import OnlineReachabilityPreservers.SteinerUnaryOriginalPrefixReadyMachine
import OnlineReachabilityPreservers.SteinerUnaryOriginalLateWorkersFinite

/-! Keep the exact phase returns from one original, already revealed prefix. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev PrefixPhasesEarly (height : ℕ) := steinerUnaryOriginalPrefixReadyMachine height
private abbrev PrefixPhasesLate (height : ℕ) := steinerUnaryOriginalLateWorkersMachine height
private abbrev PrefixPhasesOld := SteinerForestScheduledLegEndpointSymbol
private abbrev PrefixPhasesRaw := SteinerGraphSeedStartSymbol
private abbrev PrefixPhasesEarlySymbol := PrefixPhasesOld ⊕ PrefixPhasesRaw
private abbrev PrefixPhasesSymbol := PrefixPhasesOld ⊕ SteinerThinTraceSymbol
private abbrev PrefixPhasesPorts := Fin (127+1158)
private abbrev PrefixPhasesTapes := PrefixPhasesPorts → List PrefixPhasesSymbol

private instance : Fintype PrefixPhasesOld := (steinerUnaryForestOriginalRoutedEarlyReplayMachine 0).Γk₀Fin
private instance : Fintype SteinerThinTraceSymbol := (PrefixPhasesLate 0).Γk₀Fin
private instance : Fintype (PrefixPhasesEarly 0).Λ := (PrefixPhasesEarly 0).ΛFin
private instance : Fintype (PrefixPhasesEarly 0).σ := (PrefixPhasesEarly 0).σFin
private instance : Fintype (PrefixPhasesLate 0).Λ := (PrefixPhasesLate 0).ΛFin
private instance : Fintype (PrefixPhasesLate 0).σ := (PrefixPhasesLate 0).σFin

private inductive PrefixPhasesLabel where
  | early (label : (PrefixPhasesEarly 0).Λ)
  | late (label : (PrefixPhasesLate 0).Λ)
  | finish
  deriving Fintype

private abbrev PrefixPhasesRegister := (PrefixPhasesEarly 0).σ × (PrefixPhasesLate 0).σ
private abbrev PrefixPhasesCode := StackMachineTag.Program PrefixPhasesPorts PrefixPhasesSymbol PrefixPhasesLabel PrefixPhasesRegister
private def prefixPhasesInitial : PrefixPhasesRegister := ((PrefixPhasesEarly 0).initialState,(PrefixPhasesLate 0).initialState)
private def prefixPhasesEarlySlots : Fin 127 ↪ PrefixPhasesPorts := Fin.castAddEmb 1158

private def prefixPhasesLateSlots : Fin 1158 ↪ PrefixPhasesPorts where
  toFun i := ⟨if i=0 then 122 else if i=1 then 123 else 127+i.val,by
    have inside := i.isLt
    split
    · decide
    · split <;> omega⟩
  inj' := by
    intro a b eq
    have vals := congrArg (Fin.val : PrefixPhasesPorts → ℕ) eq
    change (if a=0 then 122 else if a=1 then 123 else 127+a.val)=
      (if b=0 then 122 else if b=1 then 123 else 127+b.val) at vals
    by_cases zeroA : a=0 <;> by_cases zeroB : b=0 <;> by_cases oneA : a=1 <;> by_cases oneB : b=1 <;>
      simp only [zeroA,zeroB,oneA,oneB,ite_true,ite_false,show (0 : Fin 1158)≠1 by decide,
        show (1 : Fin 1158)≠0 by decide] at vals <;>
      first | exact zeroA.trans zeroB.symm | exact oneA.trans oneB.symm | exact Fin.ext (by omega)

private def prefixPhasesEarlySymbol : PrefixPhasesEarlySymbol → PrefixPhasesSymbol
  | .inl early => Sum.inl early
  | .inr raw => Sum.inr (Sum.inr raw)

private def prefixPhasesReadEarly : PrefixPhasesSymbol → Option PrefixPhasesEarlySymbol
  | .inl early => some (Sum.inl early)
  | .inr (.inr raw) => some (Sum.inr raw)
  | .inr (.inl _) => none

private def prefixPhasesEarlyTag : StackMachineTag PrefixPhasesEarlySymbol PrefixPhasesSymbol (PrefixPhasesEarly 0).Λ
    PrefixPhasesLabel (PrefixPhasesEarly 0).σ PrefixPhasesRegister where
  writeSymbol := prefixPhasesEarlySymbol
  readSymbol := prefixPhasesReadEarly
  writeRegister r := (r,prefixPhasesInitial.2)
  readRegister := Prod.fst
  writeLabel := .early
  read_written_symbol value := by cases value <;> rfl
  read_written_register _ := rfl

private def prefixPhasesLateTag : StackMachineTag SteinerThinTraceSymbol PrefixPhasesSymbol (PrefixPhasesLate 0).Λ
    PrefixPhasesLabel (PrefixPhasesLate 0).σ PrefixPhasesRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeRegister r := (prefixPhasesInitial.1,r)
  readRegister := Prod.snd
  writeLabel := .late
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def prefixPhasesProgram (height : ℕ) : PrefixPhasesLabel → PrefixPhasesCode
  | .early label => StackIndexEmbedding.statement prefixPhasesEarlySlots
      (prefixPhasesEarlyTag.returningStatement (.late (PrefixPhasesLate height).main) ((PrefixPhasesEarly height).m label))
  | .late label => StackIndexEmbedding.statement prefixPhasesLateSlots
      (prefixPhasesLateTag.returningStatement .finish ((PrefixPhasesLate height).m label))
  | .finish => TM2.Stmt.halt

/-- Run early replay and the native late workers from one original graph, seed, and reveal word. -/
abbrev steinerUnaryOriginalPrefixPhasesMachine (height : ℕ) : FinTM2 where
  K := PrefixPhasesPorts
  k₀ := 0
  k₁ := 1282
  Γ _ := PrefixPhasesSymbol
  Λ := PrefixPhasesLabel
  σ := PrefixPhasesRegister
  main := .early (PrefixPhasesEarly height).main
  initialState := prefixPhasesInitial
  m := prefixPhasesProgram height

private abbrev PrefixPhasesHost := steinerUnaryOriginalPrefixPhasesMachine
private abbrev PrefixPhasesRun {height : ℕ} (first last : (PrefixPhasesHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (PrefixPhasesHost height).step first (some last) ticks

private def prefixPhasesLower (early : Fin 127 → List PrefixPhasesEarlySymbol) : PrefixPhasesTapes :=
  fun i => Fin.addCases (motive := fun _ => List PrefixPhasesSymbol)
    (fun j => (early j).map prefixPhasesEarlySymbol) (fun _ : Fin 1158 => []) i

private def prefixPhasesCfg (height : ℕ) (label : Option PrefixPhasesLabel) (tapes : PrefixPhasesTapes) :
    (PrefixPhasesHost height).Cfg := ⟨label,prefixPhasesInitial,tapes⟩

/-- The input is precisely the early word for the original graph, finite tape and revealed prefix. -/
def steinerUnaryOriginalPrefixPhasesStart (height : ℕ) (input : List PrefixPhasesOld) : (PrefixPhasesHost height).Cfg :=
  initList (PrefixPhasesHost height) (input.map Sum.inl)

/-- The returned early frame and each native late word are preserved at their own ports. -/
noncomputable def steinerUnaryOriginalPrefixPhasesHalted {n : ℕ} (height : ℕ)
    (graph revealed : List (Fin n × Fin n)) (tape : List Bool) : (PrefixPhasesHost height).Cfg :=
  let early := steinerUnaryOriginalPrefixReadyHalted height graph revealed tape
  let lateTrace := (distinctNonselfTrace revealed).drop (steinerEarlyCutoff n)
  let late := steinerUnaryOriginalLateWorkersFiniteAnswer height graph lateTrace tape
  prefixPhasesCfg height none (StackIndexEmbedding.tapesAt prefixPhasesLateSlots
    (fun i => (late.stk i).map Sum.inr) (prefixPhasesLower early.stk))

private def prefixPhasesThen {height : ℕ} {first middle last : (PrefixPhasesHost height).Cfg} {x y : ℕ}
    (before : PrefixPhasesRun first middle x) (after : PrefixPhasesRun middle last y) : PrefixPhasesRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem prefixPhasesEarlyChart (lower : Fin 127 → List PrefixPhasesEarlySymbol) :
    StackIndexEmbedding.tapesAt prefixPhasesEarlySlots (fun i => (lower i).map prefixPhasesEarlySymbol) (fun _ => []) =
      prefixPhasesLower lower := by
  funext p
  refine Fin.addCases (m := 127) (n := 1158) ?_ ?_ p
  · intro i
    change StackIndexEmbedding.tapesAt prefixPhasesEarlySlots (fun j => (lower j).map prefixPhasesEarlySymbol) (fun _ => [])
      (prefixPhasesEarlySlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [prefixPhasesLower,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [prefixPhasesLower,Fin.addCases_right]
    · intro j eq
      have vals := congrArg (Fin.val : PrefixPhasesPorts → ℕ) eq
      change j.val=127+i.val at vals
      omega

private theorem prefixPhasesInit (height : ℕ) (input : List PrefixPhasesOld) :
    prefixPhasesLower (initList (PrefixPhasesEarly height) (input.map Sum.inl)).stk=
      (steinerUnaryOriginalPrefixPhasesStart height input).stk := by
  funext p
  refine Fin.addCases (m := 127) (n := 1158) ?_ ?_ p
  · intro i
    by_cases zero : i=0
    · subst i
      change (input.map Sum.inl).map prefixPhasesEarlySymbol=input.map Sum.inl
      simp only [List.map_map,Function.comp_def,prefixPhasesEarlySymbol]
    · have notZero : Fin.castAdd 1158 i≠(0 : PrefixPhasesPorts) :=
        fun eq => zero (Fin.ext (congrArg (Fin.val : PrefixPhasesPorts → ℕ) eq))
      simp only [prefixPhasesLower,Fin.addCases_left,steinerUnaryOriginalPrefixPhasesStart,initList,
        dite_eq_right zero,dite_eq_right notZero,List.map_nil]
  · intro i
    have notZero : Fin.natAdd 127 i≠(0 : PrefixPhasesPorts) := by
      intro eq
      have vals := congrArg (Fin.val : PrefixPhasesPorts → ℕ) eq
      change 127+i.val=0 at vals
      omega
    simp only [prefixPhasesLower,Fin.addCases_right,steinerUnaryOriginalPrefixPhasesStart,initList,dite_eq_right notZero]

private theorem prefixPhasesLateChart {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n)) (tape : List Bool) :
    let early := steinerUnaryOriginalPrefixReadyHalted height graph revealed tape
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream ((distinctNonselfTrace revealed).drop (steinerEarlyCutoff n))
    let start := steinerUnaryOriginalLateWorkersStart height raw queue
    StackIndexEmbedding.tapesAt prefixPhasesLateSlots (fun i => (start.stk i).map Sum.inr) (prefixPhasesLower early.stk) =
      prefixPhasesLower early.stk := by
  intro early raw queue start
  have source := steinerUnaryOriginalPrefixReady_tapes height graph revealed tape
  change early.stk 122=raw.map Sum.inr ∧ early.stk 123=queue.map Sum.inr ∧ _ at source
  have available (i : Fin 1158) : (start.stk i).map Sum.inr=prefixPhasesLower early.stk (prefixPhasesLateSlots i) := by
    change ((steinerUnaryOriginalLateWorkersStart height raw queue).stk i).map Sum.inr=_
    rw [steinerUnaryOriginalLateWorkersStart_fields]
    by_cases first : i=0
    · subst i
      simp only [ite_true,show prefixPhasesLateSlots 0=Fin.castAdd 1158 (122 : Fin 127) from rfl,
        prefixPhasesLower,Fin.addCases_left,source.1,List.map_map,Function.comp_def,prefixPhasesEarlySymbol]
    · by_cases second : i=1
      · subst i
        simp only [ite_eq_right first,ite_true,show prefixPhasesLateSlots 1=Fin.castAdd 1158 (123 : Fin 127) from rfl,
          prefixPhasesLower,Fin.addCases_left,source.2.1,List.map_map,Function.comp_def,prefixPhasesEarlySymbol]
      · have upper : prefixPhasesLateSlots i=Fin.natAdd 127 i := by
          apply Fin.ext
          change (if i=0 then 122 else if i=1 then 123 else 127+i.val)=127+i.val
          rw [ite_eq_right first,ite_eq_right second]
        simp only [ite_eq_right first,ite_eq_right second,List.map_nil,upper,prefixPhasesLower,Fin.addCases_right]
  funext slot
  by_cases mapped : ∃ i,prefixPhasesLateSlots i=slot
  · obtain ⟨i,rfl⟩ := mapped
    rw [StackIndexEmbedding.tapesAt_image,available]
  · exact StackIndexEmbedding.tapesAt_extra _ _ _ (fun i eq => mapped ⟨i,eq⟩)

/-- The early worker's tape-writing bound pays for the delivered raw seed and reveal words. -/
noncomputable def steinerUnaryOriginalPrefixPhasesClock (height : ℕ) : Polynomial ℕ :=
  let early := steinerUnaryOriginalPrefixReadyClock height
  let writes := steinerFinTM2PushBound (PrefixPhasesEarly height)
  let late := steinerUnaryOriginalLateWorkersFiniteClock height
  early+late.comp (Polynomial.C 2*(Polynomial.C writes*early))+Polynomial.C 1

private theorem prefixPhasesEvalMono (poly : Polynomial ℕ) : Monotone poly.eval := by
  intro x y h
  change poly.eval x≤poly.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private noncomputable def prefixPhasesEarlyRun {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n))
    (tape : List Bool) :
    let input := encodeSteinerForestOriginalReplayContextSetup graph tape revealed
    let early := steinerUnaryOriginalPrefixReadyHalted height graph revealed tape
    PrefixPhasesRun (steinerUnaryOriginalPrefixPhasesStart height input)
      (prefixPhasesCfg height (some (.late (PrefixPhasesLate height).main)) (prefixPhasesLower early.stk))
      ((steinerUnaryOriginalPrefixReadyClock height).eval input.length) := by
  intro input early
  let E := PrefixPhasesEarly height
  let original := initList E (input.map Sum.inl)
  let A := (steinerUnaryOriginalPrefixReadyClock height).eval input.length
  have earlyRun := steinerUnaryOriginalPrefixReadyMachine_run height graph revealed tape
  let appended := prefixPhasesLower early.stk
  let startLate := PrefixPhasesLabel.late (PrefixPhasesLate height).main
  let mountEarly := StackIndexEmbedding.mountedReturn prefixPhasesEarlySlots prefixPhasesEarlyTag startLate (fun _ => [])
  have mountedEarly := StackIndexEmbedding.mountedReturn_run prefixPhasesEarlySlots prefixPhasesEarlyTag startLate (fun _ => [])
    (base := E.m) (host := prefixPhasesProgram height) (fun _ => rfl) earlyRun
  change PrefixPhasesRun (mountEarly original) (mountEarly early) A at mountedEarly
  have incoming : mountEarly original=steinerUnaryOriginalPrefixPhasesStart height input := by
    apply congrArg (fun t : PrefixPhasesTapes => (⟨some (.early E.main),prefixPhasesInitial,t⟩ : (PrefixPhasesHost height).Cfg))
    exact (prefixPhasesEarlyChart original.stk).trans (prefixPhasesInit height input)
  have outgoing : mountEarly early=prefixPhasesCfg height (some startLate) appended := by
    apply congrArg (fun t : PrefixPhasesTapes => (⟨some startLate,prefixPhasesInitial,t⟩ : (PrefixPhasesHost height).Cfg))
    exact prefixPhasesEarlyChart early.stk
  rw [incoming,outgoing] at mountedEarly
  exact mountedEarly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private noncomputable def prefixPhasesMountLateRun (height : ℕ) (appended : PrefixPhasesTapes)
    (pending late : (PrefixPhasesLate height).Cfg) (ticks : ℕ)
    (run : EvalsToInTime (PrefixPhasesLate height).step pending (some late) ticks)
    (pendingLabel : pending.l=some (PrefixPhasesLate height).main)
    (pendingRegister : pending.var=(PrefixPhasesLate height).initialState)
    (pendingTapes : StackIndexEmbedding.tapesAt prefixPhasesLateSlots (fun i => (pending.stk i).map Sum.inr) appended=appended)
    (doneLabel : late.l=none) (doneRegister : late.var=(PrefixPhasesLate height).initialState) :
    PrefixPhasesRun (prefixPhasesCfg height (some (.late (PrefixPhasesLate height).main)) appended)
      (prefixPhasesCfg height none (StackIndexEmbedding.tapesAt prefixPhasesLateSlots
        (fun i => (late.stk i).map Sum.inr) appended)) (ticks+1) := by
  let startLate := PrefixPhasesLabel.late (PrefixPhasesLate height).main
  let mountLate := StackIndexEmbedding.mountedReturn prefixPhasesLateSlots prefixPhasesLateTag .finish appended
  have mountedLate := StackIndexEmbedding.mountedReturn_run prefixPhasesLateSlots prefixPhasesLateTag .finish appended
    (base := (PrefixPhasesLate height).m) (host := prefixPhasesProgram height) (fun _ => rfl) run
  change PrefixPhasesRun (mountLate pending) (mountLate late) ticks at mountedLate
  have enterLate : mountLate pending=prefixPhasesCfg height (some startLate) appended := by
    have startLabel : (mountLate pending).l=some startLate := by
      change some ((pending.l.map PrefixPhasesLabel.late).getD PrefixPhasesLabel.finish)=_
      rw [pendingLabel]
      rfl
    have startRegister : (mountLate pending).var=prefixPhasesInitial := by
      change prefixPhasesLateTag.writeRegister pending.var=_
      rw [pendingRegister]
      rfl
    change (⟨(mountLate pending).l,(mountLate pending).var,(mountLate pending).stk⟩ : (PrefixPhasesHost height).Cfg)=_
    rw [startLabel,startRegister]
    exact congrArg (prefixPhasesCfg height (some startLate)) pendingTapes
  have endLabel : (mountLate late).l=some PrefixPhasesLabel.finish :=
    prefixPhasesLateTag.returningConfiguration_label_of_halt .finish late doneLabel
  have endRegister : (mountLate late).var=prefixPhasesInitial := by
    change prefixPhasesLateTag.writeRegister late.var=_
    rw [doneRegister]
    rfl
  have finish : PrefixPhasesRun (mountLate late) (prefixPhasesCfg height none (StackIndexEmbedding.tapesAt
      prefixPhasesLateSlots (fun i => (late.stk i).map Sum.inr) appended)) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change ((mountLate late).l.map fun label => TM2.stepAux (prefixPhasesProgram height label) (mountLate late).var (mountLate late).stk)=_
    rw [endLabel,endRegister]
    rfl
  rw [enterLate] at mountedLate
  exact prefixPhasesThen mountedLate finish

private noncomputable def prefixPhasesLateRun {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n))
    (tape : List Bool) :
    let early := steinerUnaryOriginalPrefixReadyHalted height graph revealed tape
    let lateTrace := (distinctNonselfTrace revealed).drop (steinerEarlyCutoff n)
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream lateTrace
    PrefixPhasesRun
      (prefixPhasesCfg height (some (.late (PrefixPhasesLate height).main)) (prefixPhasesLower early.stk))
      (steinerUnaryOriginalPrefixPhasesHalted height graph revealed tape)
      ((steinerUnaryOriginalLateWorkersFiniteClock height).eval (raw.length+queue.length)+1) := by
  intro early lateTrace raw queue
  let output := steinerUnaryOriginalLateWorkersFiniteAnswer height graph lateTrace tape
  have final := steinerUnaryOriginalLateWorkersFiniteAnswer_halted height graph lateTrace tape
  exact prefixPhasesMountLateRun height (prefixPhasesLower early.stk)
    (steinerUnaryOriginalLateWorkersStart height raw queue) output _
    (steinerUnaryOriginalLateWorkersFiniteMachine_run height graph lateTrace tape) rfl rfl
    (prefixPhasesLateChart height graph revealed tape) final.1 final.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- The native early and late programs execute from one current original word in polynomially many transitions. -/
noncomputable def steinerUnaryOriginalPrefixPhasesMachine_run {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n))
    (tape : List Bool) :
    let input := encodeSteinerForestOriginalReplayContextSetup graph tape revealed
    PrefixPhasesRun (steinerUnaryOriginalPrefixPhasesStart height input)
      (steinerUnaryOriginalPrefixPhasesHalted height graph revealed tape)
      ((steinerUnaryOriginalPrefixPhasesClock height).eval input.length) := by
  intro input
  let E := PrefixPhasesEarly height
  let original := initList E (input.map Sum.inl)
  let early := steinerUnaryOriginalPrefixReadyHalted height graph revealed tape
  let A := (steinerUnaryOriginalPrefixReadyClock height).eval input.length
  let P := steinerUnaryOriginalLateWorkersFiniteClock height
  let raw := encodeSteinerUnaryGraphSeedStart graph tape
  let queue := encodeSteinerUnaryCutRowStream ((distinctNonselfTrace revealed).drop (steinerEarlyCutoff n))
  let size := raw.length+queue.length
  have earlyCertificate := steinerUnaryOriginalPrefixReadyMachine_run height graph revealed tape
  have earlyRun := prefixPhasesEarlyRun height graph revealed tape
  have lateRun := prefixPhasesLateRun height graph revealed tape
  have both := prefixPhasesThen earlyRun lateRun
  let writes := steinerFinTM2PushBound E
  have graphSize := steinerFinTM2FrameLength_le E earlyCertificate 122
  have queueSize := steinerFinTM2FrameLength_le E earlyCertificate 123
  change (early.stk 122).length ≤ (original.stk 122).length+writes*A at graphSize
  change (early.stk 123).length ≤ (original.stk 123).length+writes*A at queueSize
  have words := steinerUnaryOriginalPrefixReady_tapes height graph revealed tape
  change early.stk 122=raw.map Sum.inr ∧ early.stk 123=queue.map Sum.inr ∧ _ at words
  rw [words.1,List.length_map,show original.stk 122=[] from rfl,List.length_nil,zero_add] at graphSize
  rw [words.2.1,List.length_map,show original.stk 123=[] from rfl,List.length_nil,zero_add] at queueSize
  have fits : size≤2*(writes*A) := by
    change raw.length+queue.length≤2*(writes*A)
    omega
  have charged : P.eval size≤P.eval (2*(writes*A)) := prefixPhasesEvalMono P fits
  refine ⟨both.toEvalsTo,both.steps_le_m.trans ?_⟩
  simp only [steinerUnaryOriginalPrefixPhasesClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C]
  change A+(P.eval size+1)≤A+P.eval (2*(writes*A))+1
  omega

private theorem prefixPhasesPreserveEarly (i : Fin 1158) : prefixPhasesLateSlots i≠126 := by
  intro same
  have vals := congrArg (Fin.val : PrefixPhasesPorts → ℕ) same
  change (if i=0 then 122 else if i=1 then 123 else 127+i.val)=126 at vals
  split at vals
  · omega
  · split at vals <;> omega

/-- The final early frame and the four actual late response words occupy known live ports. -/
theorem steinerUnaryOriginalPrefixPhasesHalted_tapes {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n))
    (tape : List Bool) :
    let early := steinerUnaryOriginalPrefixReadyHalted height graph revealed tape
    let late := steinerUnaryOriginalLateWorkersFiniteAnswer height graph ((distinctNonselfTrace revealed).drop (steinerEarlyCutoff n)) tape
    let out := steinerUnaryOriginalPrefixPhasesHalted height graph revealed tape
    out.stk 126=(early.stk 126).map prefixPhasesEarlySymbol ∧
      out.stk 203=(late.stk 76).map Sum.inr ∧ out.stk 922=(late.stk 795).map Sum.inr ∧
      out.stk 1126=(late.stk 999).map Sum.inr ∧ out.stk 1282=(late.stk 1155).map Sum.inr := by
  intro early late out
  let bank := StackIndexEmbedding.tapesAt prefixPhasesLateSlots (fun i => (late.stk i).map Sum.inr) (prefixPhasesLower early.stk)
  change bank 126=_ ∧ bank (prefixPhasesLateSlots 76)=_ ∧ bank (prefixPhasesLateSlots 795)=_ ∧
    bank (prefixPhasesLateSlots 999)=_ ∧ bank (prefixPhasesLateSlots 1155)=_
  have finalEarly : bank 126=(early.stk 126).map prefixPhasesEarlySymbol := by
    change StackIndexEmbedding.tapesAt prefixPhasesLateSlots (fun i => (late.stk i).map Sum.inr) (prefixPhasesLower early.stk) 126=_
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ prefixPhasesPreserveEarly]
    rfl
  exact ⟨finalEarly,StackIndexEmbedding.tapesAt_image _ _ _ 76,StackIndexEmbedding.tapesAt_image _ _ _ 795,
    StackIndexEmbedding.tapesAt_image _ _ _ 999,StackIndexEmbedding.tapesAt_image _ _ _ 1155⟩

/-- Routing and rounding consume copies, leaving the exact original graph and reveal queue at their live ports. -/
theorem steinerUnaryOriginalPrefixPhasesHalted_inputs {n : ℕ} (height : ℕ)
    (graph revealed : List (Fin n × Fin n)) (tape : List Bool) :
    let remaining := (distinctNonselfTrace revealed).drop (steinerEarlyCutoff n)
    let out := steinerUnaryOriginalPrefixPhasesHalted height graph revealed tape
    out.stk 122=(encodeSteinerUnaryGraphSeedStart graph tape).map (fun value => Sum.inr (Sum.inr value)) ∧
      out.stk 123=(encodeSteinerUnaryCutRowStream remaining).map (fun value => Sum.inr (Sum.inr value)) := by
  intro remaining out
  let early := steinerUnaryOriginalPrefixReadyHalted height graph revealed tape
  let late := steinerUnaryOriginalLateWorkersFiniteAnswer height graph remaining tape
  let words := fun i => (late.stk i).map (Sum.inr : SteinerThinTraceSymbol → PrefixPhasesSymbol)
  let bank := StackIndexEmbedding.tapesAt prefixPhasesLateSlots words (prefixPhasesLower early.stk)
  have fields := steinerUnaryOriginalLateWorkersFiniteAnswer_inputs height graph remaining tape
  change late.stk 0=_ ∧ late.stk 1=_ at fields
  change bank (prefixPhasesLateSlots 0)=_ ∧ bank (prefixPhasesLateSlots 1)=_
  simp only [bank,StackIndexEmbedding.tapesAt_image,words,fields.1,fields.2,List.map_map,Function.comp_def,and_self]

end OnlineReachabilityPreservers
