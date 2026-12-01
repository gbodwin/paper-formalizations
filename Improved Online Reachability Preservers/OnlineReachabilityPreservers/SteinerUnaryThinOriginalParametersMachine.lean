import OnlineReachabilityPreservers.SteinerUnaryThinCacheDimensionsMachine
import OnlineReachabilityPreservers.SteinerUnaryThinParametersMachine

/-! Prepare the thin solver's parameters from the live counts of the decoded original input. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinOriginalParamSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinOriginalParamWord := List ThinOriginalParamSymbol
private abbrev ThinOriginalParamPorts := Fin (34+29)
private abbrev ThinOriginalParamCache (height : ℕ) := steinerUnaryThinCacheDimensionsMachine height
private abbrev ThinOriginalParamWorker := steinerUnaryThinParametersMachine
private instance : Fintype ThinOriginalParamSymbol := ThinOriginalParamWorker.Γk₀Fin
private instance : DecidableEq ThinOriginalParamSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype (ThinOriginalParamCache 0).Λ := (ThinOriginalParamCache 0).ΛFin
private instance : Fintype (ThinOriginalParamCache 0).σ := (ThinOriginalParamCache 0).σFin
private instance : Fintype ThinOriginalParamWorker.Λ := ThinOriginalParamWorker.ΛFin
private instance : Fintype ThinOriginalParamWorker.σ := ThinOriginalParamWorker.σFin

private inductive ThinOriginalParamLabel where
  | cache (state : (ThinOriginalParamCache 0).Λ) | gate | parameter (state : ThinOriginalParamWorker.Λ)
  | finish
  deriving Fintype

private abbrev ThinOriginalParamRegister :=
  Option ThinOriginalParamSymbol × (ThinOriginalParamCache 0).σ × ThinOriginalParamWorker.σ
private abbrev ThinOriginalParamCode :=
  StackMachineTag.Program ThinOriginalParamPorts ThinOriginalParamSymbol ThinOriginalParamLabel ThinOriginalParamRegister
private def thinOriginalParamInitial : ThinOriginalParamRegister :=
  (none,(ThinOriginalParamCache 0).initialState,ThinOriginalParamWorker.initialState)
private def thinOriginalParamCacheSlots : Fin 34 ↪ ThinOriginalParamPorts := Fin.castAddEmb 29
private def thinOriginalParamSlots : Fin 29 ↪ ThinOriginalParamPorts where
  toFun i := ⟨if i.val=13 ∨ i.val=14 then i.val else 34+i.val,by split <;> omega⟩
  inj' := by
    intro a b same
    have values := congrArg (Fin.val : ThinOriginalParamPorts→ℕ) same
    change (if a.val=13 ∨ a.val=14 then a.val else 34+a.val)=
      (if b.val=13 ∨ b.val=14 then b.val else 34+b.val) at values
    apply Fin.ext
    split_ifs at values <;> omega

private def thinOriginalParamCacheTag : StackMachineTag ThinOriginalParamSymbol ThinOriginalParamSymbol
    (ThinOriginalParamCache 0).Λ ThinOriginalParamLabel (ThinOriginalParamCache 0).σ ThinOriginalParamRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister cache := (none,cache,ThinOriginalParamWorker.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .cache
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinOriginalParamWorkerTag : StackMachineTag ThinOriginalParamSymbol ThinOriginalParamSymbol
    ThinOriginalParamWorker.Λ ThinOriginalParamLabel ThinOriginalParamWorker.σ ThinOriginalParamRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister parameter := (none,(ThinOriginalParamCache 0).initialState,parameter)
  readRegister := fun r => r.2.2
  writeLabel := .parameter
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinOriginalParamEntry : ThinOriginalParamLabel := .parameter ThinOriginalParamWorker.main
private def thinOriginalParamProgram (height : ℕ) : ThinOriginalParamLabel → ThinOriginalParamCode
  | .cache state => StackIndexEmbedding.statement thinOriginalParamCacheSlots
      (thinOriginalParamCacheTag.returningStatement .gate ((ThinOriginalParamCache height).m state))
  | .gate => peek 4 (fun _ current => (current,(ThinOriginalParamCache 0).initialState,ThinOriginalParamWorker.initialState)) <|
      branch (fun r => decide (r.1=some (steinerLateSeedStatusTag .ready)))
        (load (fun _ => thinOriginalParamInitial) (goto fun _ => thinOriginalParamEntry))
        (load (fun _ => thinOriginalParamInitial) halt)
  | .parameter state => StackIndexEmbedding.statement thinOriginalParamSlots
      (thinOriginalParamWorkerTag.returningStatement .finish (ThinOriginalParamWorker.m state))
  | .finish => load (fun _ => thinOriginalParamInitial) halt

/-- The parameter worker shares just the two count tapes with the original cache. -/
abbrev steinerUnaryThinOriginalParametersMachine (height : ℕ) : FinTM2 where
  K := ThinOriginalParamPorts
  k₀ := 5
  k₁ := 53
  Γ _ := ThinOriginalParamSymbol
  Λ := ThinOriginalParamLabel
  σ := ThinOriginalParamRegister
  main := .cache (ThinOriginalParamCache height).main
  initialState := thinOriginalParamInitial
  m := thinOriginalParamProgram height

private abbrev ThinOriginalParamHost := steinerUnaryThinOriginalParametersMachine
private abbrev ThinOriginalParamRun {height : ℕ} (first last : (ThinOriginalParamHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (ThinOriginalParamHost height).step first (some last) ticks
private def thinOriginalParamExtend (cache : Fin 34 → ThinOriginalParamWord) : ThinOriginalParamPorts → ThinOriginalParamWord :=
  Fin.addCases cache (fun _ : Fin 29 => [])

/-- Start with the same graph and finite tape input as the native cache initializer. -/
def steinerUnaryThinOriginalParametersStart (height : ℕ) (input : ThinOriginalParamWord) : (ThinOriginalParamHost height).Cfg :=
  ⟨some (ThinOriginalParamHost height).main,thinOriginalParamInitial,
    thinOriginalParamExtend (steinerUnaryThinCacheDimensionsStart height input).stk⟩

/-- A seed shortage returns the cache's original reply with every parameter work tape empty. -/
def steinerUnaryThinOriginalParametersFailed (height : ℕ) (cache : (ThinOriginalParamCache height).Cfg) :
    (ThinOriginalParamHost height).Cfg :=
  ⟨none,thinOriginalParamInitial,thinOriginalParamExtend cache.stk⟩

/-- An accepted seed adds all four parameter words alongside the existing cache. -/
noncomputable def steinerUnaryThinOriginalParametersReady (height : ℕ) (cache : (ThinOriginalParamCache height).Cfg)
    (vertices arcs : ℕ) : (ThinOriginalParamHost height).Cfg :=
  ⟨none,thinOriginalParamInitial,StackIndexEmbedding.tapesAt thinOriginalParamSlots
    (steinerUnaryThinParametersHalted vertices arcs []).stk (thinOriginalParamExtend cache.stk)⟩

private def thinOriginalParamThen {height : ℕ} {first middle last : (ThinOriginalParamHost height).Cfg} {x y : ℕ}
    (before : ThinOriginalParamRun first middle x) (after : ThinOriginalParamRun middle last y) :
    ThinOriginalParamRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinOriginalParamCacheMounted (height : ℕ) (state : (ThinOriginalParamCache height).Cfg) :
    (ThinOriginalParamHost height).Cfg :=
  StackIndexEmbedding.mountedReturn thinOriginalParamCacheSlots thinOriginalParamCacheTag .gate (fun _ => []) state

private theorem thinOriginalParamCacheMounted_tapes (height : ℕ) (state : (ThinOriginalParamCache height).Cfg) :
    (thinOriginalParamCacheMounted height state).stk=thinOriginalParamExtend state.stk := by
  change StackIndexEmbedding.tapesAt thinOriginalParamCacheSlots (fun i => (state.stk i).map id) (fun _ => [])=_
  simp only [List.map_id]
  funext port
  refine Fin.addCases ?_ ?_ port
  · intro i
    simp only [thinOriginalParamExtend,Fin.addCases_left]
    change StackIndexEmbedding.tapesAt thinOriginalParamCacheSlots state.stk (fun _ => []) (thinOriginalParamCacheSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinOriginalParamExtend,Fin.addCases_right]
    · intro child same
      have values := congrArg (Fin.val : ThinOriginalParamPorts→ℕ) same
      change child.val=34+i.val at values
      omega

private noncomputable def thinOriginalParamWorkerMounted (height : ℕ) (cache : (ThinOriginalParamCache height).Cfg)
    (state : ThinOriginalParamWorker.Cfg) : (ThinOriginalParamHost height).Cfg :=
  StackIndexEmbedding.mountedReturn thinOriginalParamSlots thinOriginalParamWorkerTag .finish
    (thinOriginalParamExtend cache.stk) state

private theorem thinOriginalParamWorkerMounted_tapes (height : ℕ) (cache : (ThinOriginalParamCache height).Cfg)
    (state : ThinOriginalParamWorker.Cfg) :
    (thinOriginalParamWorkerMounted height cache state).stk=
      StackIndexEmbedding.tapesAt thinOriginalParamSlots state.stk (thinOriginalParamExtend cache.stk) := by
  change StackIndexEmbedding.tapesAt thinOriginalParamSlots (fun i => (state.stk i).map id) (thinOriginalParamExtend cache.stk)=_
  simp only [List.map_id]

private theorem thinOriginalParamWorkerInput (height : ℕ) (cache : (ThinOriginalParamCache height).Cfg) (n m : ℕ)
    (vertices : cache.stk 13=List.replicate n (steinerGraphSeedWordSymbol (some true)))
    (arcs : cache.stk 14=List.replicate m (steinerGraphSeedWordSymbol (some true))) :
    (thinOriginalParamWorkerMounted height cache (steinerUnaryThinParametersStart n m [])).stk=
      thinOriginalParamExtend cache.stk := by
  rw [thinOriginalParamWorkerMounted_tapes]
  funext port
  by_cases used : ∃ i, thinOriginalParamSlots i=port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,steinerUnaryThinParametersStart_tapes]
    by_cases i13 : i=13
    · subst i
      change List.replicate n (steinerGraphSeedWordSymbol (some true))=
        thinOriginalParamExtend cache.stk (Fin.castAdd 29 (13 : Fin 34))
      rw [thinOriginalParamExtend,Fin.addCases_left,vertices]
    by_cases i14 : i=14
    · subst i
      change List.replicate m (steinerGraphSeedWordSymbol (some true))=
        thinOriginalParamExtend cache.stk (Fin.castAdd 29 (14 : Fin 34))
      rw [thinOriginalParamExtend,Fin.addCases_left,arcs]
    have fresh : thinOriginalParamSlots i=Fin.natAdd 34 i := by
      apply Fin.ext
      have apart : ¬ (i.val=13 ∨ i.val=14) := by
        rintro (h|h)
        · exact i13 (Fin.ext h)
        · exact i14 (Fin.ext h)
      change (if i.val=13 ∨ i.val=14 then i.val else 34+i.val)=34+i.val
      rw [ite_eq_right apart]
    rw [fresh,thinOriginalParamExtend,Fin.addCases_right,ite_eq_right i13,ite_eq_right i14]
    split_ifs <;> rfl
  · exact StackIndexEmbedding.tapesAt_extra _ _ _ (fun i same => used ⟨i,same⟩)

private noncomputable def thinOriginalParamCacheRun (height : ℕ) (input : ThinOriginalParamWord)
    {cache : (ThinOriginalParamCache height).Cfg}
    (run : EvalsToInTime (ThinOriginalParamCache height).step (steinerUnaryThinCacheDimensionsStart height input)
      (some cache) ((steinerUnaryThinCacheDimensionsClock height).eval input.length)) :
    ThinOriginalParamRun (steinerUnaryThinOriginalParametersStart height input) (thinOriginalParamCacheMounted height cache)
      ((steinerUnaryThinCacheDimensionsClock height).eval input.length) := by
  have child := StackIndexEmbedding.mountedReturn_run thinOriginalParamCacheSlots thinOriginalParamCacheTag .gate
    (fun _ => []) (base := (ThinOriginalParamCache height).m) (host := thinOriginalParamProgram height) (fun _ => rfl) run
  let initial := steinerUnaryThinCacheDimensionsStart height input
  change ThinOriginalParamRun (thinOriginalParamCacheMounted height initial) (thinOriginalParamCacheMounted height cache) _ at child
  have start : thinOriginalParamCacheMounted height initial=steinerUnaryThinOriginalParametersStart height input :=
    congrArg (TM2.Cfg.mk (some (ThinOriginalParamHost height).main) thinOriginalParamInitial)
      (thinOriginalParamCacheMounted_tapes height initial)
  rw [start] at child
  exact child

private def thinOriginalParamGate (height : ℕ) (cache : (ThinOriginalParamCache height).Cfg) (ended : cache.l=none) :
    ThinOriginalParamRun (thinOriginalParamCacheMounted height cache)
      ⟨if (cache.stk 4).head?=some (steinerLateSeedStatusTag .ready) then some thinOriginalParamEntry else none,
        thinOriginalParamInitial,thinOriginalParamExtend cache.stk⟩ 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have gate : (thinOriginalParamCacheMounted height cache).l=some ThinOriginalParamLabel.gate :=
    thinOriginalParamCacheTag.returningConfiguration_label_of_halt .gate cache ended
  have status : thinOriginalParamExtend cache.stk 4=cache.stk 4 := rfl
  change ((thinOriginalParamCacheMounted height cache).l.map fun l => TM2.stepAux (thinOriginalParamProgram height l)
    (thinOriginalParamCacheMounted height cache).var (thinOriginalParamCacheMounted height cache).stk) = _
  rw [gate,thinOriginalParamCacheMounted_tapes]
  simp only [Option.map_some,thinOriginalParamProgram,TM2.stepAux,status]
  split_ifs with ready
  · simp only [ready,decide_true,Bool.cond_true]
    rfl
  · simp only [ready,decide_false,Bool.cond_false]
    rfl

/-- The parameter budget is polynomial in the length of the original graph and finite seed word. -/
noncomputable def steinerUnaryThinOriginalParametersClock (height : ℕ) : Polynomial ℕ :=
  let cache := steinerUnaryThinCacheDimensionsClock height
  let countBound := Polynomial.X+Polynomial.C (steinerFinTM2PushBound (ThinOriginalParamCache height))*cache
  cache+steinerUnaryThinParametersClock.comp countBound+Polynomial.C 2

/-- Continue the accepted original-cache run with the live counts already held on its tapes. -/
noncomputable def steinerUnaryThinOriginalParametersMachine_accept (height : ℕ) (input : ThinOriginalParamWord)
    (cache : (ThinOriginalParamCache height).Cfg) (n m : ℕ) (ended : cache.l=none)
    (status : cache.stk 4=[steinerLateSeedStatusTag .ready])
    (vertices : cache.stk 13=List.replicate n (steinerGraphSeedWordSymbol (some true)))
    (arcs : cache.stk 14=List.replicate m (steinerGraphSeedWordSymbol (some true)))
    (run : EvalsToInTime (ThinOriginalParamCache height).step (steinerUnaryThinCacheDimensionsStart height input)
      (some cache) ((steinerUnaryThinCacheDimensionsClock height).eval input.length)) :
    ThinOriginalParamRun (steinerUnaryThinOriginalParametersStart height input)
      (steinerUnaryThinOriginalParametersReady height cache n m)
      ((steinerUnaryThinOriginalParametersClock height).eval input.length) := by
  let first := steinerUnaryThinParametersStart n m []
  let last := steinerUnaryThinParametersHalted n m []
  let saved := thinOriginalParamExtend cache.stk
  have scan := thinOriginalParamCacheRun height input run
  have start : thinOriginalParamWorkerMounted height cache first=⟨some thinOriginalParamEntry,thinOriginalParamInitial,saved⟩ :=
    congrArg (TM2.Cfg.mk (some thinOriginalParamEntry) thinOriginalParamInitial)
      (thinOriginalParamWorkerInput height cache n m vertices arcs)
  have gate : ThinOriginalParamRun (thinOriginalParamCacheMounted height cache)
      (thinOriginalParamWorkerMounted height cache first) 1 := by
    have selected : (cache.stk 4).head?=some (steinerLateSeedStatusTag .ready) := by rw [status]; rfl
    have stage := thinOriginalParamGate height cache ended
    simp only [ite_eq_left selected] at stage
    rw [start]
    exact stage
  have native := StackIndexEmbedding.mountedReturn_run thinOriginalParamSlots thinOriginalParamWorkerTag .finish saved
    (base := ThinOriginalParamWorker.m) (host := thinOriginalParamProgram height) (fun _ => rfl)
    (steinerUnaryThinParametersMachine_run n m [])
  let out := thinOriginalParamWorkerMounted height cache last
  change ThinOriginalParamRun (thinOriginalParamWorkerMounted height cache first) out _ at native
  have halt : ThinOriginalParamRun out (steinerUnaryThinOriginalParametersReady height cache n m) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have label : out.l=some ThinOriginalParamLabel.finish :=
      thinOriginalParamWorkerTag.returningConfiguration_label_of_halt .finish last rfl
    change (out.l.map fun l => TM2.stepAux (thinOriginalParamProgram height l) out.var out.stk)=_
    rw [label,thinOriginalParamWorkerMounted_tapes]
    rfl
  have all := thinOriginalParamThen (thinOriginalParamThen (thinOriginalParamThen scan gate) native) halt
  let work := (steinerUnaryThinCacheDimensionsClock height).eval input.length
  let growth := steinerFinTM2PushBound (ThinOriginalParamCache height)
  have v := steinerFinTM2FrameLength_le (ThinOriginalParamCache height) run 13
  have e := steinerFinTM2FrameLength_le (ThinOriginalParamCache height) run 14
  rw [vertices,List.length_replicate] at v
  rw [arcs,List.length_replicate] at e
  change n≤0+growth*work at v
  change m≤0+growth*work at e
  have bound := steinerUnaryThinParametersTime_le (n := n) (m := m) (size := input.length+growth*work) (by omega) (by omega)
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [steinerUnaryThinOriginalParametersClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_C]
  change work+1+steinerUnaryThinParametersTime n m+1≤work+steinerUnaryThinParametersClock.eval (input.length+growth*work)+2
  omega

/-- A rejected original cache is carried to the output without starting a parameter worker. -/
noncomputable def steinerUnaryThinOriginalParametersMachine_reject (height : ℕ) (input : ThinOriginalParamWord)
    (cache : (ThinOriginalParamCache height).Cfg) (ended : cache.l=none)
    (reject : (cache.stk 4).head?≠some (steinerLateSeedStatusTag .ready))
    (run : EvalsToInTime (ThinOriginalParamCache height).step (steinerUnaryThinCacheDimensionsStart height input)
      (some cache) ((steinerUnaryThinCacheDimensionsClock height).eval input.length)) :
    ThinOriginalParamRun (steinerUnaryThinOriginalParametersStart height input)
      (steinerUnaryThinOriginalParametersFailed height cache) ((steinerUnaryThinOriginalParametersClock height).eval input.length) := by
  have gate := thinOriginalParamGate height cache ended
  simp only [ite_eq_right reject] at gate
  change ThinOriginalParamRun _ (steinerUnaryThinOriginalParametersFailed height cache) _ at gate
  have all := thinOriginalParamThen (thinOriginalParamCacheRun height input run) gate
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [steinerUnaryThinOriginalParametersClock,Polynomial.eval_add,Polynomial.eval_C]
  omega

/-- The exact four solver parameters now sit beside the original graph and cached sample fields. -/
theorem steinerUnaryThinOriginalParametersReady_words (height : ℕ) (cache : (ThinOriginalParamCache height).Cfg) (n m : ℕ) :
    let out := steinerUnaryThinOriginalParametersReady height cache n m
    let bit := steinerGraphSeedWordSymbol ∘ some
    out.stk 37=(thinRoundingFactor n (steinerThinThreshold n)).bits.map bit ∧
      out.stk 39=m.bits.map bit ∧
      out.stk 53=steinerUnaryThinZeroTableAnswer (n*n) (m+1) ∧
      out.stk 58=encodeSteinerUnaryCutRowStream (steinerAllArcQueries n) := by
  change StackIndexEmbedding.tapesAt thinOriginalParamSlots _ _ (thinOriginalParamSlots 3)=_ ∧
    StackIndexEmbedding.tapesAt thinOriginalParamSlots _ _ (thinOriginalParamSlots 5)=_ ∧
    StackIndexEmbedding.tapesAt thinOriginalParamSlots _ _ (thinOriginalParamSlots 19)=_ ∧
    StackIndexEmbedding.tapesAt thinOriginalParamSlots _ _ (thinOriginalParamSlots 24)=_
  simp only [StackIndexEmbedding.tapesAt_image]
  exact steinerUnaryThinParametersHalted_words n m []

/-- All original cache fields other than the two shared count tapes are passive during parameter generation. -/
theorem steinerUnaryThinOriginalParametersReady_cache (height : ℕ) (cache : (ThinOriginalParamCache height).Cfg)
    (n m : ℕ) (port : Fin 34) (notVertices : port.val≠13) (notArcs : port.val≠14) :
    (steinerUnaryThinOriginalParametersReady height cache n m).stk (Fin.castAdd 29 port)=cache.stk port := by
  change StackIndexEmbedding.tapesAt thinOriginalParamSlots _ (thinOriginalParamExtend cache.stk) (Fin.castAdd 29 port)=_
  rw [StackIndexEmbedding.tapesAt_extra]
  · simp only [thinOriginalParamExtend,Fin.addCases_left]
  · intro i same
    have values := congrArg (Fin.val : ThinOriginalParamPorts→ℕ) same
    change (if i.val=13 ∨ i.val=14 then i.val else 34+i.val)=port.val at values
    split_ifs at values <;> omega

/-- The original unary counts are still available beside the new parameter words. -/
theorem steinerUnaryThinOriginalParametersReady_counts (height : ℕ) (cache : (ThinOriginalParamCache height).Cfg)
    (n m : ℕ) :
    let out := steinerUnaryThinOriginalParametersReady height cache n m
    let bit := steinerGraphSeedWordSymbol (some true)
    out.stk 13=List.replicate n bit ∧ out.stk 14=List.replicate m bit := by
  change StackIndexEmbedding.tapesAt thinOriginalParamSlots _ _ (thinOriginalParamSlots 13)=_ ∧
    StackIndexEmbedding.tapesAt thinOriginalParamSlots _ _ (thinOriginalParamSlots 14)=_
  simp only [StackIndexEmbedding.tapesAt_image]
  exact steinerUnaryThinParametersHalted_counts n m []

private abbrev ThinOriginalParamSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool

/-- The accepted original graph and finite tape produce all four live solver parameters. -/
noncomputable def steinerUnaryThinOriginalParametersMachine_ready (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool) (seed : ThinOriginalParamSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed) :
    let input := encodeSteinerUnaryGraphSeedStart graph (List.ofFn bits++external)
    let cache := steinerUnaryThinCacheDimensionsAccepted height graph external seed
    ThinOriginalParamRun (steinerUnaryThinOriginalParametersStart height input)
      (steinerUnaryThinOriginalParametersReady height cache n graph.toFinset.card)
      ((steinerUnaryThinOriginalParametersClock height).eval input.length) := by
  intro input cache
  have words := steinerUnaryThinCacheDimensionsAccepted_counts height graph external seed
  exact steinerUnaryThinOriginalParametersMachine_accept height input cache n graph.toFinset.card rfl words.1
    words.2.1 words.2.2 (steinerUnaryThinCacheDimensionsMachine_ready height graph bits external seed decoded)

/-- Insufficient original samples keep the exact cache reply and leave all parameter banks vacant. -/
noncomputable def steinerUnaryThinOriginalParametersMachine_sampleShort (height : ℕ) {n : ℕ}
    (graph : List (Fin n × Fin n)) (tape : List Bool) (short : tape.length<steinerBitBudget graph.toFinset height) :
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    let packet := steinerUnaryThinCachePacketHalted .sampleShort [] (steinerUnaryThinCacheGraph graph).reverse
      (steinerUnaryThinCacheKeys graph).reverse [] [] []
    let cache := steinerUnaryThinCacheDimensionsFailed height (steinerUnaryThinCacheOriginHalted height packet)
    ThinOriginalParamRun (steinerUnaryThinOriginalParametersStart height input)
      (steinerUnaryThinOriginalParametersFailed height cache) ((steinerUnaryThinOriginalParametersClock height).eval input.length) := by
  intro input packet cache
  have rejected : (cache.stk 4).head?≠some (steinerLateSeedStatusTag .ready) := by
    change some (steinerLateSeedStatusTag .sampleShort)≠some (steinerLateSeedStatusTag .ready)
    decide
  exact steinerUnaryThinOriginalParametersMachine_reject height input cache rfl rejected
    (steinerUnaryThinCacheDimensionsMachine_sampleShort height graph tape short)

/-- A full-budget decoder failure likewise preserves the exact unread external tape and status. -/
noncomputable def steinerUnaryThinOriginalParametersMachine_decoderShort (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=none) :
    let input := encodeSteinerUnaryGraphSeedStart graph (List.ofFn bits++external)
    let tail := Sum.inl ()::external.map (steinerGraphSeedWordSymbol ∘ some)
    let packet := steinerUnaryThinCachePacketHalted .decoderShort tail (steinerUnaryThinCacheGraph graph).reverse
      (steinerUnaryThinCacheKeys graph).reverse [] [] []
    let cache := steinerUnaryThinCacheDimensionsFailed height (steinerUnaryThinCacheOriginHalted height packet)
    ThinOriginalParamRun (steinerUnaryThinOriginalParametersStart height input)
      (steinerUnaryThinOriginalParametersFailed height cache) ((steinerUnaryThinOriginalParametersClock height).eval input.length) := by
  intro input tail packet cache
  have rejected : (cache.stk 4).head?≠some (steinerLateSeedStatusTag .ready) := by
    change some (steinerLateSeedStatusTag .decoderShort)≠some (steinerLateSeedStatusTag .ready)
    decide
  exact steinerUnaryThinOriginalParametersMachine_reject height input cache rfl rejected
    (steinerUnaryThinCacheDimensionsMachine_decoderShort height graph bits external decoded)

end OnlineReachabilityPreservers
