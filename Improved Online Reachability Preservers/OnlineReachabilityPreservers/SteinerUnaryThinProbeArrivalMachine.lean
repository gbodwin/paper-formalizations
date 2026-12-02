import OnlineReachabilityPreservers.SteinerUnaryThinRawArrivalStepMachine
import OnlineReachabilityPreservers.SteinerUnaryVertexCandidateRowsMachine

/-! Generate the complete probe word from the supplied unary dimension. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinProbeBuilder := steinerUnaryAllVertexCandidatesMachine
private abbrev ThinProbeArrival := steinerUnaryThinRawArrivalStepMachine
private abbrev ThinProbeSymbol := SteinerThinAdmissionSymbol
private abbrev ThinProbeWord := List ThinProbeSymbol
private abbrev ThinProbeGraphWord := List SteinerGraphSeedStartSymbol
private abbrev ThinProbeRows := List SteinerForestScheduledLegEndpointSymbol
private abbrev ThinProbePorts := Fin (80+2)

private instance : Inhabited ThinProbeSymbol := ⟨Sum.inl (Sum.inl ())⟩
private instance : Fintype ThinProbeBuilder.Λ := ThinProbeBuilder.ΛFin
private instance : Fintype ThinProbeArrival.Λ := ThinProbeArrival.ΛFin
private instance : Fintype ThinProbeBuilder.σ := ThinProbeBuilder.σFin
private instance : Fintype ThinProbeArrival.σ := ThinProbeArrival.σFin
private instance : Fintype ThinProbeSymbol := ThinProbeArrival.Γk₀Fin

private inductive ThinProbeLabel where
  | copy | restore
  | probes (stage : ThinProbeBuilder.Λ)
  | admit (stage : ThinProbeArrival.Λ)
  | finish
  deriving Fintype

private abbrev ThinProbeRegister := Option ThinProbeSymbol × ThinProbeBuilder.σ × ThinProbeArrival.σ
private abbrev ThinProbeProgram :=
  StackMachineTag.Program ThinProbePorts ThinProbeSymbol ThinProbeLabel ThinProbeRegister

private def thinProbeInitial : ThinProbeRegister := (none,ThinProbeBuilder.initialState,ThinProbeArrival.initialState)
private def thinProbeEntry : ThinProbeLabel := .admit ThinProbeArrival.main
private def thinProbeBuildSlots : Fin 3 ↪ ThinProbePorts := ⟨![81,64,80],by decide⟩
private def thinProbeArrivalSlots : Fin 80 ↪ ThinProbePorts := Fin.castAddEmb 2

private def thinProbeCopy : StackWordCopy ThinProbePorts ThinProbeSymbol ThinProbeLabel ThinProbeRegister where
  source := 71
  scratch := 80
  destination := 81
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some (.probes ThinProbeBuilder.main)
  initial := thinProbeInitial
  record := fun symbol => (symbol,ThinProbeBuilder.initialState,ThinProbeArrival.initialState)
  read := Prod.fst
  read_record _ := rfl

private def thinProbeBuildTag :
    StackMachineTag SteinerGraphSeedStartSymbol ThinProbeSymbol ThinProbeBuilder.Λ
      ThinProbeLabel ThinProbeBuilder.σ ThinProbeRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun r => (none,r,ThinProbeArrival.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .probes
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinProbeArrivalTag :
    StackMachineTag ThinProbeSymbol ThinProbeSymbol ThinProbeArrival.Λ ThinProbeLabel
      ThinProbeArrival.σ ThinProbeRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (none,ThinProbeBuilder.initialState,r)
  readRegister := fun r => r.2.2
  writeLabel := .admit
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinProbeProgram : ThinProbeLabel → ThinProbeProgram
  | .copy => thinProbeCopy.scanCode
  | .restore => thinProbeCopy.restorePart.code
  | .probes stage => StackIndexEmbedding.statement thinProbeBuildSlots
      (thinProbeBuildTag.returningStatement thinProbeEntry (ThinProbeBuilder.m stage))
  | .admit stage => StackIndexEmbedding.statement thinProbeArrivalSlots
      (thinProbeArrivalTag.returningStatement .finish (ThinProbeArrival.m stage))
  | .finish => halt

/-- The native worker prepares both the request row and the vertex probes. -/
abbrev steinerUnaryThinProbeArrivalMachine : FinTM2 where
  K := ThinProbePorts
  k₀ := 72
  k₁ := 73
  Γ _ := ThinProbeSymbol
  Λ := ThinProbeLabel
  σ := ThinProbeRegister
  main := .copy
  initialState := thinProbeInitial
  m := thinProbeProgram

private abbrev ThinProbeHost := steinerUnaryThinProbeArrivalMachine
private abbrev ThinProbeRun (first last : ThinProbeHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinProbeHost.step first (some last) ticks

private def thinProbeTapes (low : Fin 80 → ThinProbeWord) : ThinProbePorts → ThinProbeWord :=
  Fin.addCases (m := 80) (n := 2) (motive := fun _ => ThinProbeWord) low (fun _ => [])

private def thinProbeArrivalCfg (phase : Option ThinProbeLabel) (state : ThinProbeArrival.Cfg) : ThinProbeHost.Cfg :=
  ⟨phase,(none,ThinProbeBuilder.initialState,state.var),thinProbeTapes state.stk⟩

/-- The graph, cutoff, unary dimension, candidate and saved history are the
inputs. The candidate query and the probe fields start empty. -/
def steinerUnaryThinProbeArrivalStart (graph : ThinProbeGraphWord) (bits : List Bool) (cap : ℕ)
    (carry : ThinProbeGraphWord) (candidate seen suffix : ThinProbeRows) : ThinProbeHost.Cfg :=
  ⟨some .copy,thinProbeInitial,thinProbeTapes
    (steinerUnaryThinRawArrivalStepStart graph [] bits cap carry candidate seen suffix).stk⟩

private theorem thinProbeArrivalMount (low : Fin 80 → ThinProbeWord) :
    StackIndexEmbedding.tapesAt thinProbeArrivalSlots low (fun _ => []) = thinProbeTapes low := by
  funext port
  refine Fin.addCases ?_ ?_ port
  · intro i
    change (StackIndexEmbedding.tapesAt thinProbeArrivalSlots low _) (thinProbeArrivalSlots i) = _
    rw [StackIndexEmbedding.tapesAt_image]
    simp [thinProbeTapes]
  · intro i
    have outside (j : Fin 80) : thinProbeArrivalSlots j ≠ Fin.natAdd 80 i := by
      intro eq
      have values := congrArg Fin.val eq
      change j.val=80+i.val at values
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [thinProbeTapes,Fin.addCases_right]

private theorem thinProbeArrivalMounted (state : ThinProbeArrival.Cfg) (phase : ThinProbeLabel)
    (label : (thinProbeArrivalTag.returningConfiguration .finish state).l=some phase) :
    StackIndexEmbedding.mountedReturn thinProbeArrivalSlots thinProbeArrivalTag .finish (fun _ => []) state =
      thinProbeArrivalCfg (some phase) state := by
  change (⟨(thinProbeArrivalTag.returningConfiguration .finish state).l,
    (none,ThinProbeBuilder.initialState,state.var),
    StackIndexEmbedding.tapesAt thinProbeArrivalSlots (fun i => (state.stk i).map id) (fun _ => [])⟩
    : ThinProbeHost.Cfg) = _
  simp only [label,List.map_id,thinProbeArrivalMount]
  rfl

private theorem thinProbeBuildMount (low : Fin 80 → ThinProbeWord) (input output : ThinProbeWord) :
    StackIndexEmbedding.tapesAt thinProbeBuildSlots ![input,output,[]] (thinProbeTapes low) =
      Function.update (thinProbeTapes (Function.update low 64 output)) 81 input := by
  funext slot
  by_cases source : slot = 81
  · subst slot
    change (StackIndexEmbedding.tapesAt thinProbeBuildSlots _ _) (thinProbeBuildSlots 0) = _
    rw [StackIndexEmbedding.tapesAt_image]
    rfl
  by_cases destination : slot = 64
  · subst slot
    change (StackIndexEmbedding.tapesAt thinProbeBuildSlots _ _) (thinProbeBuildSlots 1) = _
    rw [StackIndexEmbedding.tapesAt_image]
    rfl
  by_cases scratch : slot = 80
  · subst slot
    change (StackIndexEmbedding.tapesAt thinProbeBuildSlots _ _) (thinProbeBuildSlots 2) = _
    rw [StackIndexEmbedding.tapesAt_image]
    rfl
  have outside (i : Fin 3) : thinProbeBuildSlots i ≠ slot := by
    fin_cases i <;> exact Ne.symm (by assumption)
  rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne source]
  have unchanged (p : ThinProbePorts) (ne : p ≠ 64) :
      thinProbeTapes low p = thinProbeTapes (Function.update low 64 output) p := by
    refine Fin.addCases ?_ ?_ p ne
    · intro i off
      simp only [thinProbeTapes,Fin.addCases_left]
      have different : i ≠ (64 : Fin 80) := by
        intro eq
        subst i
        exact off rfl
      rw [Function.update_of_ne different]
    · intro i _
      simp only [thinProbeTapes,Fin.addCases_right]
  exact unchanged slot destination

private def thinProbeThen {first middle last : ThinProbeHost.Cfg} {m n : ℕ}
    (before : ThinProbeRun first middle m) (after : ThinProbeRun middle last n) : ThinProbeRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinProbePrepare (graph : ThinProbeGraphWord) (bits : List Bool) (n : ℕ)
    (carry : ThinProbeGraphWord) (candidate seen suffix : ThinProbeRows) :
    let probes := encodeSteinerUnaryIntervalVertexSummary (List.finRange n)
    ThinProbeRun (steinerUnaryThinProbeArrivalStart graph bits n carry candidate seen suffix)
      (thinProbeArrivalCfg (some thinProbeEntry)
        (steinerUnaryThinRawArrivalStepStart graph probes bits n carry candidate seen suffix))
      ((2*n+2)+(5*n^2+2*n+3)) := by
  intro probes
  let bare := steinerUnaryThinRawArrivalStepStart graph [] bits n carry candidate seen suffix
  let ready := steinerUnaryThinRawArrivalStepStart graph probes bits n carry candidate seen suffix
  let seed := encodeSteinerUnaryAllVertexCandidates n
  let tagged : ThinProbeWord := seed.map Sum.inl
  let tapes := thinProbeTapes bare.stk
  have seedShape : tagged = List.replicate n (Sum.inl (steinerGraphSeedWordSymbol (some true))) := by
    change (List.replicate n (steinerGraphSeedWordSymbol (some true))).map Sum.inl = _
    rw [List.map_replicate]
  have length : tagged.length = n := by rw [seedShape,List.length_replicate]
  have reverse : tagged.reverse = tagged := by rw [seedShape,List.reverse_replicate]
  have takeCap : tapes 71 = tagged := rfl
  have copied := thinProbeCopy.run (host := thinProbeProgram) rfl rfl tagged tapes takeCap rfl
  change ThinProbeRun (steinerUnaryThinProbeArrivalStart graph bits n carry candidate seen suffix)
    ⟨some (.probes ThinProbeBuilder.main),thinProbeInitial,Function.update tapes 81 (tagged.reverse++[])⟩ _ at copied
  rw [reverse,List.append_nil,length] at copied
  have probe := steinerUnaryAllVertexCandidatesMachine_run n
  change EvalsToInTime ThinProbeBuilder.step (initList ThinProbeBuilder seed)
    (some (haltList ThinProbeBuilder probes)) _ at probe
  have mounted := StackIndexEmbedding.mountedReturn_run thinProbeBuildSlots thinProbeBuildTag thinProbeEntry
    tapes (base := ThinProbeBuilder.m) (host := thinProbeProgram) (fun _ => rfl) probe
  have startMount : StackIndexEmbedding.mountedReturn thinProbeBuildSlots thinProbeBuildTag thinProbeEntry
      tapes (initList ThinProbeBuilder seed) =
        (⟨some (.probes ThinProbeBuilder.main),thinProbeInitial,Function.update tapes 81 tagged⟩ : ThinProbeHost.Cfg) := by
    change (⟨some (.probes ThinProbeBuilder.main),thinProbeInitial,
      StackIndexEmbedding.tapesAt thinProbeBuildSlots
        (fun i => ((initList ThinProbeBuilder seed).stk i).map Sum.inl) tapes⟩ : ThinProbeHost.Cfg) = _
    have words : (fun i : Fin 3 => ((initList ThinProbeBuilder seed).stk i).map
        (Sum.inl : SteinerGraphSeedStartSymbol → ThinProbeSymbol)) = ![tagged,[],[]] := by
      funext i
      fin_cases i <;> rfl
    have empty : bare.stk 64 = [] := rfl
    have matchLow : Function.update bare.stk 64 [] = bare.stk := Function.update_eq_self_iff.mpr empty.symm
    rw [words,thinProbeBuildMount,matchLow]
  have stopMount : StackIndexEmbedding.mountedReturn thinProbeBuildSlots thinProbeBuildTag thinProbeEntry
      tapes (haltList ThinProbeBuilder probes) = thinProbeArrivalCfg (some thinProbeEntry) ready := by
    change (⟨some thinProbeEntry,thinProbeInitial,StackIndexEmbedding.tapesAt thinProbeBuildSlots
      (fun i => ((haltList ThinProbeBuilder probes).stk i).map Sum.inl) tapes⟩ : ThinProbeHost.Cfg) = _
    have words : (fun i : Fin 3 => ((haltList ThinProbeBuilder probes).stk i).map
        (Sum.inl : SteinerGraphSeedStartSymbol → ThinProbeSymbol)) =
        ![[],probes.map Sum.inl,[]] := by
      funext i
      fin_cases i <;> rfl
    have field : ready.stk = Function.update bare.stk 64 (probes.map Sum.inl) :=
      steinerUnaryThinRawArrivalStepStart_setProbes graph probes bits n carry candidate seen suffix
    have empty : Function.update (thinProbeTapes ready.stk) 81 [] = thinProbeTapes ready.stk :=
      Function.update_eq_self _ _
    rw [words,thinProbeBuildMount,← field,empty]
    rfl
  rw [startMount,stopMount] at mounted
  exact thinProbeThen copied mounted

/-- Generate the fixed probes once for this reveal and feed the native
reachability test and history update without another input query word. -/
noncomputable def steinerUnaryThinProbeArrivalMachine_run {n : ℕ}
    (graph past : List (Fin n × Fin n)) (demand : Fin n × Fin n) (bits : List Bool)
    (carry : ThinProbeGraphWord) (suffix : ThinProbeRows) :
    let threshold := binaryWordValue bits
    let prior := (thinStandaloneArrivals graph.toFinset threshold past).reverse
    let next := (thinStandaloneArrivals graph.toFinset threshold (past++[demand])).reverse
    let candidate := steinerForestOriginalRoundArrivalWord demand
    let saved := prior.flatMap steinerForestOriginalRoundArrivalWord
    let changed := next.flatMap steinerForestOriginalRoundArrivalWord
    let graphWord := steinerUnaryOriginalLateGraph graph
    let readyFields := steinerUnaryThinClassifierFrameFields graph demand threshold
    let fits := (reachInterval graph.toFinset demand).card ≤ threshold
    let mode : SteinerLateIntervalRoute n := if fits then .thin else .missedThick
    let keep := decide fits && steinerForestOriginalDemandFresh demand prior
    let admit := (6*n*(prior.length+1)+8)+((2*n+4)*bits.length+2+
      (3*(2*n*(graph.length+n)+4*n+8)+17)+1+
      steinerUnaryThinAdmissionClock.eval (n+graph.length+prior.length)+1)+1
    let arrival := (6*n+3)+(admit+1+(6*n+5)+1)+1
    let time := (2*n+2)+(5*n^2+2*n+3)+arrival+1
    Σ result : ThinProbeHost.Cfg, Subtype
      (fun _ : ThinProbeRun (steinerUnaryThinProbeArrivalStart graphWord bits n carry candidate saved suffix)
        result time => result.l=none ∧
        result.stk 48=(steinerUnaryLateIntervalRouteReply mode carry).map Sum.inl ∧
        result.stk 54=(steinerForestOriginalDemandFreshAnswer demand prior suffix).map Sum.inr ∧
        result.stk 61=[steinerUnaryThinAdmissionFlag keep] ∧ result.stk 65=(readyFields 3).map Sum.inl ∧
        result.stk 71=(List.replicate n (steinerGraphSeedWordSymbol (some true))).map Sum.inl ∧
        result.stk 72=candidate.map Sum.inr ∧ result.stk 73=changed.map Sum.inr ∧
        result.stk 78=[] ∧ result.stk 79=[] ∧ result.stk 80=[] ∧ result.stk 81=[]) := by
  intro threshold prior next candidate saved changed graphWord readyFields fits mode keep admit arrival time
  let probes := encodeSteinerUnaryIntervalVertexSummary (List.finRange n)
  let ready := steinerUnaryThinRawArrivalStepStart graphWord probes bits n carry candidate saved suffix
  have prepared := thinProbePrepare graphWord bits n carry candidate saved suffix
  obtain ⟨closed,run,halted,reached,fresh,flag,clipped,cap,request,history,temp₁,temp₂⟩ :=
    steinerUnaryThinRawArrivalStepMachine_run graph past demand bits carry suffix
  change EvalsToInTime ThinProbeArrival.step ready (some closed) _ at run
  have mounted := StackIndexEmbedding.mountedReturn_run thinProbeArrivalSlots thinProbeArrivalTag .finish
    (fun _ => []) (base := ThinProbeArrival.m) (host := thinProbeProgram) (fun _ => rfl) run
  have done := thinProbeArrivalTag.returningConfiguration_label_of_halt .finish closed halted
  rw [thinProbeArrivalMounted ready thinProbeEntry rfl,thinProbeArrivalMounted closed .finish done] at mounted
  let last := thinProbeArrivalCfg none closed
  have finish : ThinProbeRun (thinProbeArrivalCfg (some .finish) closed) last 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact ⟨last,thinProbeThen (thinProbeThen prepared mounted) finish,
    rfl,reached,fresh,flag,clipped,cap,request,history,temp₁,temp₂,rfl,rfl⟩

end OnlineReachabilityPreservers
