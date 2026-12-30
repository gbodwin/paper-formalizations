import OnlineReachabilityPreservers.SteinerUnaryLateThinPrefixMachine
import OnlineReachabilityPreservers.SteinerUnaryThinOriginalPhase

/-! Run the native thin controller on exactly the requests selected from the revealed late prefix. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev LateThinPhaseSymbol := SteinerThinTraceSymbol
private abbrev LateThinPhaseWord := List LateThinPhaseSymbol
private abbrev LateThinPhaseRaw := List SteinerGraphSeedStartSymbol
private abbrev LateThinPhasePorts := Fin (86+158)
private abbrev LateThinPhaseSelect (height : ℕ) := steinerUnaryLateThinPrefixMachine height
private abbrev LateThinPhaseSolve (height : ℕ) := steinerUnaryThinOriginalReplayMachine height
private instance : Fintype LateThinPhaseSymbol := (LateThinPhaseSolve 0).Γk₀Fin
private instance : Fintype (LateThinPhaseSelect 0).Λ := (LateThinPhaseSelect 0).ΛFin
private instance : Fintype (LateThinPhaseSelect 0).σ := (LateThinPhaseSelect 0).σFin
private instance : Fintype (LateThinPhaseSolve 0).Λ := (LateThinPhaseSolve 0).ΛFin
private instance : Fintype (LateThinPhaseSolve 0).σ := (LateThinPhaseSolve 0).σFin

private inductive LateThinPhaseLabel where
  | select (state : (LateThinPhaseSelect 0).Λ) | solve (state : (LateThinPhaseSolve 0).Λ) | finish
  deriving Fintype

private abbrev LateThinPhaseRegister := (LateThinPhaseSelect 0).σ × (LateThinPhaseSolve 0).σ
private abbrev LateThinPhaseCode := StackMachineTag.Program LateThinPhasePorts LateThinPhaseSymbol
  LateThinPhaseLabel LateThinPhaseRegister
private def lateThinPhaseInitial : LateThinPhaseRegister := ((LateThinPhaseSelect 0).initialState,(LateThinPhaseSolve 0).initialState)
private def lateThinPhaseSelectSlots : Fin 86 ↪ LateThinPhasePorts := Fin.castAddEmb 158
private def lateThinPhaseRoute : Equiv.Perm LateThinPhasePorts :=
  (Equiv.swap (91 : LateThinPhasePorts) 82).trans (Equiv.swap (243 : LateThinPhasePorts) 85)

/-- Share the retained original input and the live selected queue with the thin solver. -/
def steinerUnaryOriginalLateThinPhaseSolveSlots : Fin 158 ↪ LateThinPhasePorts where
  toFun i := lateThinPhaseRoute (Fin.natAdd 86 i)
  inj' _ _ same := (Fin.natAddEmb 86).injective (lateThinPhaseRoute.injective same)

private theorem lateThinPhaseOtherSlot (port : Fin 158) (raw : port.val≠5) (queue : port.val≠157) :
    steinerUnaryOriginalLateThinPhaseSolveSlots port=Fin.natAdd 86 port := by
  have away (j : LateThinPhasePorts) (apart : 86+port.val≠j.val) : Fin.natAdd 86 port≠j :=
    fun same => apart (congrArg (Fin.val : LateThinPhasePorts→ℕ) same)
  change lateThinPhaseRoute (Fin.natAdd 86 port)=_
  simp only [lateThinPhaseRoute,Equiv.trans_apply,
    Equiv.swap_apply_of_ne_of_ne (away 91 (by change 86+port.val≠91; omega)) (away 82 (by change 86+port.val≠82; omega)),
    Equiv.swap_apply_of_ne_of_ne (away 243 (by change 86+port.val≠243; omega)) (away 85 (by change 86+port.val≠85; omega))]

private def lateThinPhaseSelectTag : StackMachineTag SteinerGraphSeedStartSymbol LateThinPhaseSymbol
    (LateThinPhaseSelect 0).Λ LateThinPhaseLabel (LateThinPhaseSelect 0).σ LateThinPhaseRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.elim (fun _ => none) some
  writeRegister selection := (selection,(LateThinPhaseSolve 0).initialState)
  readRegister := Prod.fst
  writeLabel := .select
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateThinPhaseSolveTag : StackMachineTag LateThinPhaseSymbol LateThinPhaseSymbol
    (LateThinPhaseSolve 0).Λ LateThinPhaseLabel (LateThinPhaseSolve 0).σ LateThinPhaseRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister solve := ((LateThinPhaseSelect 0).initialState,solve)
  readRegister := Prod.snd
  writeLabel := .solve
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateThinPhaseSolveEntry (height : ℕ) : LateThinPhaseLabel := .solve (LateThinPhaseSolve height).main
private def lateThinPhaseProgram (height : ℕ) : LateThinPhaseLabel → LateThinPhaseCode
  | .select state => StackIndexEmbedding.statement lateThinPhaseSelectSlots
      (lateThinPhaseSelectTag.returningStatement (lateThinPhaseSolveEntry height) ((LateThinPhaseSelect height).m state))
  | .solve state => StackIndexEmbedding.statement steinerUnaryOriginalLateThinPhaseSolveSlots
      (lateThinPhaseSolveTag.returningStatement .finish ((LateThinPhaseSolve height).m state))
  | .finish => load (fun _ => lateThinPhaseInitial) halt

/-- Select and then serve the exact thin sequence from one already revealed late prefix. -/
abbrev steinerUnaryOriginalLateThinPhaseMachine (height : ℕ) : FinTM2 where
  K := LateThinPhasePorts
  k₀ := 82
  k₁ := 232
  Γ _ := LateThinPhaseSymbol
  Λ := LateThinPhaseLabel
  σ := LateThinPhaseRegister
  main := .select (LateThinPhaseSelect height).main
  initialState := lateThinPhaseInitial
  m := lateThinPhaseProgram height

private abbrev LateThinPhaseHost := steinerUnaryOriginalLateThinPhaseMachine
private abbrev LateThinPhaseRun {height : ℕ} (first last : (LateThinPhaseHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (LateThinPhaseHost height).step first (some last) ticks
private abbrev LateThinPhaseTapes := LateThinPhasePorts → LateThinPhaseWord
private def lateThinPhaseTapes (selection : Fin 86 → LateThinPhaseRaw) (saved : LateThinPhaseWord) : LateThinPhaseTapes :=
  Fin.addCases (fun i => (selection i).map Sum.inr) (fun i : Fin 158 => if i.val=146 then saved else [])

/-- Give the native worker only the original input and the revealed late prefix. -/
def steinerUnaryOriginalLateThinPhaseStart (height : ℕ) (input queue : LateThinPhaseRaw)
    (saved : LateThinPhaseWord) : (LateThinPhaseHost height).Cfg :=
  ⟨some (LateThinPhaseHost height).main,lateThinPhaseInitial,
    lateThinPhaseTapes (steinerUnaryLateThinPrefixStart height input queue).stk saved⟩

/-- Keep the inactive selector tapes beside the actual solver response. -/
noncomputable def steinerUnaryOriginalLateThinPhaseHalted (height : ℕ) (selection : (LateThinPhaseSelect height).Cfg)
    (result : (LateThinPhaseSolve height).Cfg) (saved : LateThinPhaseWord) : (LateThinPhaseHost height).Cfg :=
  ⟨none,lateThinPhaseInitial,StackIndexEmbedding.tapesAt steinerUnaryOriginalLateThinPhaseSolveSlots
    result.stk (lateThinPhaseTapes selection.stk saved)⟩

private def lateThinPhaseThen {height : ℕ} {first middle last : (LateThinPhaseHost height).Cfg} {x y : ℕ}
    (before : LateThinPhaseRun first middle x) (after : LateThinPhaseRun middle last y) :
    LateThinPhaseRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def lateThinPhaseSelectMounted (height : ℕ) (saved : LateThinPhaseWord)
    (state : (LateThinPhaseSelect height).Cfg) : (LateThinPhaseHost height).Cfg :=
  StackIndexEmbedding.mountedReturn lateThinPhaseSelectSlots lateThinPhaseSelectTag (lateThinPhaseSolveEntry height)
    (lateThinPhaseTapes (fun _ => []) saved) state
private theorem lateThinPhaseSelectMounted_tapes (height : ℕ) (saved : LateThinPhaseWord)
    (state : (LateThinPhaseSelect height).Cfg) :
    (lateThinPhaseSelectMounted height saved state).stk=lateThinPhaseTapes state.stk saved := by
  change StackIndexEmbedding.tapesAt lateThinPhaseSelectSlots (fun i => (state.stk i).map Sum.inr)
    (lateThinPhaseTapes (fun _ => []) saved)=_
  funext port
  refine Fin.addCases (m := 86) (n := 158) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt lateThinPhaseSelectSlots (fun i => (state.stk i).map Sum.inr)
      (lateThinPhaseTapes (fun _ => []) saved) (lateThinPhaseSelectSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [lateThinPhaseTapes,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [lateThinPhaseTapes,Fin.addCases_right]
    · intro j same
      have values := congrArg (Fin.val : LateThinPhasePorts→ℕ) same
      change j.val=86+i.val at values
      omega

private noncomputable def lateThinPhaseSolveMounted (height : ℕ) (tapes : LateThinPhaseTapes)
    (state : (LateThinPhaseSolve height).Cfg) : (LateThinPhaseHost height).Cfg :=
  StackIndexEmbedding.mountedReturn steinerUnaryOriginalLateThinPhaseSolveSlots lateThinPhaseSolveTag .finish tapes state
private theorem lateThinPhaseSolveMounted_tapes (height : ℕ) (tapes : LateThinPhaseTapes)
    (state : (LateThinPhaseSolve height).Cfg) :
    (lateThinPhaseSolveMounted height tapes state).stk=
      StackIndexEmbedding.tapesAt steinerUnaryOriginalLateThinPhaseSolveSlots state.stk tapes := by
  change StackIndexEmbedding.tapesAt steinerUnaryOriginalLateThinPhaseSolveSlots (fun i => (state.stk i).map id) tapes=_
  simp only [List.map_id]

private theorem lateThinPhaseInput (height : ℕ) (input rows : LateThinPhaseRaw) (saved : LateThinPhaseWord)
    (selection : (LateThinPhaseSelect height).Cfg) (raw : selection.stk 82=input) (chronological : selection.stk 85=rows)
    (port : Fin 158) :
    (steinerUnaryThinOriginalReplayStart height input (rows.map Sum.inr) saved).stk port=
      lateThinPhaseTapes selection.stk saved (steinerUnaryOriginalLateThinPhaseSolveSlots port) := by
  rw [steinerUnaryThinOriginalReplayStart_tapes]
  by_cases first : port.val=5
  · have index : port=5 := Fin.ext first
    subst port
    change input.map Sum.inr=lateThinPhaseTapes selection.stk saved (Fin.castAdd 158 (82 : Fin 86))
    simp only [lateThinPhaseTapes,Fin.addCases_left,raw]
  by_cases next : port.val=157
  · have index : port=157 := Fin.ext next
    subst port
    change rows.map Sum.inr=lateThinPhaseTapes selection.stk saved (Fin.castAdd 158 (85 : Fin 86))
    simp only [lateThinPhaseTapes,Fin.addCases_left,chronological]
  rw [ite_eq_right first,ite_eq_right next,lateThinPhaseOtherSlot port first next]
  simp only [lateThinPhaseTapes,Fin.addCases_right]

private noncomputable def lateThinPhaseCombine (height : ℕ) (input queue rows : LateThinPhaseRaw) (saved : LateThinPhaseWord)
    (selected : (LateThinPhaseSelect height).Cfg) (ended : selected.l=none) (cleared : selected.var=(LateThinPhaseSelect height).initialState)
    (raw : selected.stk 82=input) (ordered : selected.stk 85=rows)
    (result : (LateThinPhaseSolve height).Cfg) (halted : result.l=none) {x y : ℕ}
    (selection : EvalsToInTime (LateThinPhaseSelect height).step (steinerUnaryLateThinPrefixStart height input queue) (some selected) x)
    (solve : EvalsToInTime (LateThinPhaseSolve height).step (steinerUnaryThinOriginalReplayStart height input
      (rows.map Sum.inr) saved) (some result) y) :
    LateThinPhaseRun (steinerUnaryOriginalLateThinPhaseStart height input queue saved)
      (steinerUnaryOriginalLateThinPhaseHalted height selected result saved) (x+y+1) := by
  let tapes := lateThinPhaseTapes selected.stk saved
  let ready := steinerUnaryThinOriginalReplayStart height input (rows.map Sum.inr) saved
  let initial := steinerUnaryLateThinPrefixStart height input queue
  have first := StackIndexEmbedding.mountedReturn_run lateThinPhaseSelectSlots lateThinPhaseSelectTag (lateThinPhaseSolveEntry height)
    (lateThinPhaseTapes (fun _ => []) saved) (base := (LateThinPhaseSelect height).m) (host := lateThinPhaseProgram height)
    (fun _ => rfl) selection
  change LateThinPhaseRun (lateThinPhaseSelectMounted height saved initial) (lateThinPhaseSelectMounted height saved selected) x at first
  have start : lateThinPhaseSelectMounted height saved initial=steinerUnaryOriginalLateThinPhaseStart height input queue saved :=
    congrArg (TM2.Cfg.mk (some (LateThinPhaseHost height).main) lateThinPhaseInitial)
      (lateThinPhaseSelectMounted_tapes height saved initial)
  rw [start] at first
  have matchWords : StackIndexEmbedding.tapesAt steinerUnaryOriginalLateThinPhaseSolveSlots ready.stk tapes=tapes := by
    funext p
    by_cases owned : ∃ i, steinerUnaryOriginalLateThinPhaseSolveSlots i=p
    · obtain ⟨i,rfl⟩ := owned
      rw [StackIndexEmbedding.tapesAt_image]
      exact lateThinPhaseInput height input rows saved selected raw ordered i
    · exact StackIndexEmbedding.tapesAt_extra _ _ _ (fun i equal => owned ⟨i,equal⟩)
  have before : lateThinPhaseSelectMounted height saved selected=⟨some (lateThinPhaseSolveEntry height),lateThinPhaseInitial,tapes⟩ := by
    have label : (lateThinPhaseSelectMounted height saved selected).l=some (lateThinPhaseSolveEntry height) :=
      lateThinPhaseSelectTag.returningConfiguration_label_of_halt (lateThinPhaseSolveEntry height) selected ended
    have register : (lateThinPhaseSelectMounted height saved selected).var=lateThinPhaseInitial := by
      change lateThinPhaseSelectTag.writeRegister selected.var=_
      rw [cleared]
      rfl
    calc
      _ = (⟨(lateThinPhaseSelectMounted height saved selected).l,
        (lateThinPhaseSelectMounted height saved selected).var,(lateThinPhaseSelectMounted height saved selected).stk⟩ :
          (LateThinPhaseHost height).Cfg) := rfl
      _ = _ := by rw [label,register,lateThinPhaseSelectMounted_tapes]
  have enter : lateThinPhaseSolveMounted height tapes ready=⟨some (lateThinPhaseSolveEntry height),lateThinPhaseInitial,tapes⟩ :=
    congrArg (TM2.Cfg.mk (some (lateThinPhaseSolveEntry height)) lateThinPhaseInitial)
      ((lateThinPhaseSolveMounted_tapes height tapes ready).trans matchWords)
  have second := StackIndexEmbedding.mountedReturn_run steinerUnaryOriginalLateThinPhaseSolveSlots lateThinPhaseSolveTag .finish tapes
    (base := (LateThinPhaseSolve height).m) (host := lateThinPhaseProgram height) (fun _ => rfl) solve
  let done := lateThinPhaseSolveMounted height tapes result
  change LateThinPhaseRun (lateThinPhaseSolveMounted height tapes ready) done y at second
  rw [enter,← before] at second
  have finish : LateThinPhaseRun done (steinerUnaryOriginalLateThinPhaseHalted height selected result saved) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have label : done.l=some LateThinPhaseLabel.finish :=
      lateThinPhaseSolveTag.returningConfiguration_label_of_halt .finish result halted
    change (done.l.map fun l => TM2.stepAux (lateThinPhaseProgram height l) done.var done.stk)=_
    rw [label,lateThinPhaseSolveMounted_tapes]
    rfl
  exact lateThinPhaseThen (lateThinPhaseThen first second) finish

private abbrev LateThinPhaseSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool

/-- Charge selection and service in the original graph, seed, and already revealed request lengths. -/
noncomputable def steinerUnaryOriginalLateThinPhaseClock (height : ℕ) : Polynomial ℕ :=
  let selection := (steinerUnaryLateThinPrefixClock height).comp (Polynomial.X+Polynomial.C 1)
  let field := Polynomial.X+Polynomial.C (steinerFinTM2PushBound (LateThinPhaseSelect height))*selection
  selection+(steinerUnaryThinOriginalReplayClock height).comp field+Polynomial.C 1

private theorem lateThinPhaseEvalMono (poly : Polynomial ℕ) : Monotone poly.eval := by
  intro x y order
  change poly.eval x≤poly.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _)

/-- With an accepted original seed, the native solver acts on the exact distinct late thin prefix. -/
noncomputable def steinerUnaryOriginalLateThinPhaseMachine_run (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : LateThinPhaseSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed)
    (requests : List (Fin n × Fin n)) (saved : LateThinPhaseWord) :
    let tape := List.ofFn bits++external
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream requests
    let seedArchive := steinerUnaryLateHubSeedPrefix graph tape
    let admitted := steinerUnaryLateThinReplayRows height graph tape [] requests
    let selected := steinerUnaryLateThinPrefixHalted height input seedArchive (encodeSteinerUnaryCutRowStream admitted)
    let result := steinerUnaryThinOriginalPhaseAnswer height graph external seed admitted saved
    LateThinPhaseRun (steinerUnaryOriginalLateThinPhaseStart height input queue saved)
      (steinerUnaryOriginalLateThinPhaseHalted height selected result saved)
      ((steinerUnaryOriginalLateThinPhaseClock height).eval (input.length+queue.length)) := by
  intro tape input queue seedArchive admitted selected result
  let rows := encodeSteinerUnaryCutRowStream admitted
  have selection := steinerUnaryLateThinPrefixMachine_run height graph tape requests
  have solve := steinerUnaryThinOriginalPhaseMachine_run height graph bits external seed decoded admitted saved
  have frames := steinerUnaryLateThinPrefixHalted_words height input seedArchive rows
  have whole := lateThinPhaseCombine height input queue rows saved selected rfl rfl frames.1 frames.2.2 result rfl selection solve
  let size := input.length+queue.length
  let spent := (steinerUnaryLateThinPrefixClock height).eval (seedArchive.length+queue.length)
  let growth := steinerFinTM2PushBound (LateThinPhaseSelect height)
  have out := steinerFinTM2FrameLength_le (LateThinPhaseSelect height) selection 85
  change (selected.stk 85).length≤0+growth*spent at out
  rw [frames.2.2] at out
  have padded : seedArchive.length+queue.length=size+1 := by
    simp only [seedArchive,steinerUnaryLateHubSeedPrefix,List.length_reverse,List.length_append,List.length_singleton]
    change input.length+1+queue.length=size+1
    dsimp only [size]
    omega
  have lateBound : input.length+(encodeSteinerUnaryThinQueue admitted).length≤size+growth*spent := by
    simp only [encodeSteinerUnaryThinQueue,List.length_map]
    change input.length+rows.length≤_
    dsimp only [size]
    omega
  have charge := lateThinPhaseEvalMono (steinerUnaryThinOriginalReplayClock height) lateBound
  change (steinerUnaryThinOriginalReplayClock height).eval (input.length+(encodeSteinerUnaryThinQueue admitted).length)≤
    (steinerUnaryThinOriginalReplayClock height).eval (size+growth*spent) at charge
  refine ⟨whole.toEvalsTo,whole.steps_le_m.trans ?_⟩
  simp only [steinerUnaryOriginalLateThinPhaseClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_mul]
  change spent+(steinerUnaryThinOriginalReplayClock height).eval (input.length+(encodeSteinerUnaryThinQueue admitted).length)+1≤_
  rw [← padded]
  exact Nat.add_le_add_right (Nat.add_le_add_left charge spent) 1


/-- Read the actual solver's readiness status through the late phase mount. -/
theorem steinerUnaryOriginalLateThinPhaseHalted_status (height : ℕ) (selected : (LateThinPhaseSelect height).Cfg)
    (solved : (LateThinPhaseSolve height).Cfg) (saved : LateThinPhaseWord) :
    (steinerUnaryOriginalLateThinPhaseHalted height selected solved saved).stk 90=solved.stk 4 := by
  change StackIndexEmbedding.tapesAt steinerUnaryOriginalLateThinPhaseSolveSlots solved.stk
    (lateThinPhaseTapes selected.stk saved) (steinerUnaryOriginalLateThinPhaseSolveSlots 4)=_
  exact StackIndexEmbedding.tapesAt_image _ _ _ 4

/-- Charge selection, startup and the two finite-seed failure returns. -/
noncomputable def steinerUnaryOriginalLateThinPhaseRejectedClock (height : ℕ) : Polynomial ℕ :=
  (steinerUnaryLateThinPrefixClock height).comp (Polynomial.X+Polynomial.C 1)+
    steinerUnaryThinOriginalStartupClock height+Polynomial.C 2

private noncomputable def lateThinPhaseRejectedResult (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) (requests : List (Fin n × Fin n)) (status : SteinerLateSeedStatus) (unread : LateThinPhaseRaw)
    (saved : LateThinPhaseWord) : (LateThinPhaseSolve height).Cfg :=
  let admitted := steinerUnaryLateThinReplayRows height graph tape [] requests
  let packet := steinerUnaryThinCachePacketHalted status unread (steinerUnaryThinCacheGraph graph).reverse
    (steinerUnaryThinCacheKeys graph).reverse [] [] []
  let cache := steinerUnaryThinCacheDimensionsFailed height (steinerUnaryThinCacheOriginHalted height packet)
  let param := steinerUnaryThinOriginalParametersFailed height cache
  let startup := steinerUnaryThinOriginalStartupFailed height param
  steinerUnaryThinOriginalReplayFailed height startup (encodeSteinerUnaryThinQueue admitted) saved

/-- Keep the exact returned seed status and preserved archives after a failed late startup. -/
noncomputable def steinerUnaryOriginalLateThinPhaseRejected (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) (requests : List (Fin n × Fin n)) (status : SteinerLateSeedStatus) (unread : LateThinPhaseRaw)
    (saved : LateThinPhaseWord) : (LateThinPhaseHost height).Cfg :=
  let input := encodeSteinerUnaryGraphSeedStart graph tape
  let admitted := steinerUnaryLateThinReplayRows height graph tape [] requests
  let selected := steinerUnaryLateThinPrefixHalted height input (steinerUnaryLateHubSeedPrefix graph tape)
    (encodeSteinerUnaryCutRowStream admitted)
  steinerUnaryOriginalLateThinPhaseHalted height selected (lateThinPhaseRejectedResult height graph tape requests status unread saved) saved

/-- The actual failed late replay leaves its exact status on the native purchase gate tape. -/
theorem steinerUnaryOriginalLateThinPhaseRejected_fields (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) (requests : List (Fin n × Fin n)) (status : SteinerLateSeedStatus) (unread : LateThinPhaseRaw)
    (saved : LateThinPhaseWord) :
    let out := steinerUnaryOriginalLateThinPhaseRejected height graph tape requests status unread saved
    out.l=none ∧ out.var=(LateThinPhaseHost height).initialState ∧ out.stk 90=[Sum.inr (steinerLateSeedStatusTag status)] := by
  intro out
  refine ⟨rfl,rfl,?_⟩
  change (steinerUnaryOriginalLateThinPhaseRejected height graph tape requests status unread saved).stk 90=_
  rw [steinerUnaryOriginalLateThinPhaseRejected,steinerUnaryOriginalLateThinPhaseHalted_status]
  rfl

set_option maxRecDepth 1600 in
private noncomputable def lateThinPhaseRejectRun (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) (requests : List (Fin n × Fin n)) (status : SteinerLateSeedStatus) (unread : LateThinPhaseRaw)
    (saved : LateThinPhaseWord)
    (underlying :
      let input := encodeSteinerUnaryGraphSeedStart graph tape
      let admitted := steinerUnaryLateThinReplayRows height graph tape [] requests
      EvalsToInTime (LateThinPhaseSolve height).step
        (steinerUnaryThinOriginalReplayStart height input (encodeSteinerUnaryThinQueue admitted) saved)
        (some (lateThinPhaseRejectedResult height graph tape requests status unread saved))
        ((steinerUnaryThinOriginalStartupClock height).eval input.length+1)) :
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream requests
    LateThinPhaseRun (steinerUnaryOriginalLateThinPhaseStart height input queue saved)
      (steinerUnaryOriginalLateThinPhaseRejected height graph tape requests status unread saved)
      ((steinerUnaryOriginalLateThinPhaseRejectedClock height).eval (input.length+queue.length)) := by
  intro input queue
  let seed := steinerUnaryLateHubSeedPrefix graph tape
  let selectedRows := encodeSteinerUnaryCutRowStream (steinerUnaryLateThinReplayRows height graph tape [] requests)
  let selected := steinerUnaryLateThinPrefixHalted height input seed selectedRows
  let result := lateThinPhaseRejectedResult height graph tape requests status unread saved
  have select := steinerUnaryLateThinPrefixMachine_run height graph tape requests
  have fields := steinerUnaryLateThinPrefixHalted_words height input seed selectedRows
  have run := lateThinPhaseCombine height input queue selectedRows saved selected rfl rfl fields.1 fields.2.2
    result rfl select underlying
  have prefixLength : seed.length+queue.length=input.length+queue.length+1 := by
    simp only [seed,steinerUnaryLateHubSeedPrefix,List.length_append,List.length_singleton,List.length_reverse]
    change input.length+1+queue.length=_
    omega
  let setup := steinerUnaryThinOriginalStartupClock height
  have cost : setup.eval input.length≤setup.eval (input.length+queue.length) :=
    lateThinPhaseEvalMono setup (Nat.le_add_right input.length queue.length)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryOriginalLateThinPhaseRejectedClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_C,
    Polynomial.eval_X]
  change (steinerUnaryLateThinPrefixClock height).eval (seed.length+queue.length)+(setup.eval input.length+1)+1≤
    (steinerUnaryLateThinPrefixClock height).eval (input.length+queue.length+1)+setup.eval (input.length+queue.length)+2
  rw [prefixLength]
  omega

/-- The original sample-short branch returns the actual late phase with its sample-short status. -/
noncomputable def steinerUnaryOriginalLateThinPhaseMachine_sampleShort (height : ℕ) {n : ℕ}
    (graph : List (Fin n × Fin n)) (tape : List Bool) (short : tape.length<steinerBitBudget graph.toFinset height)
    (requests : List (Fin n × Fin n)) (saved : LateThinPhaseWord) :
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream requests
    LateThinPhaseRun (steinerUnaryOriginalLateThinPhaseStart height input queue saved)
      (steinerUnaryOriginalLateThinPhaseRejected height graph tape requests .sampleShort [] saved)
      ((steinerUnaryOriginalLateThinPhaseRejectedClock height).eval (input.length+queue.length)) :=
  lateThinPhaseRejectRun height graph tape requests .sampleShort [] saved
    (steinerUnaryThinOriginalReplayMachine_sampleShort height graph tape short
      (encodeSteinerUnaryThinQueue (steinerUnaryLateThinReplayRows height graph tape [] requests)) saved)

/-- The exact-budget decoder-short branch preserves its unread external tape. -/
noncomputable def steinerUnaryOriginalLateThinPhaseMachine_decoderShort (height : ℕ) {n : ℕ}
    (graph : List (Fin n × Fin n)) (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (failed : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=none)
    (requests : List (Fin n × Fin n)) (saved : LateThinPhaseWord) :
    let tape := List.ofFn bits++external
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream requests
    let unread := Sum.inl ()::external.map (steinerGraphSeedWordSymbol ∘ some)
    LateThinPhaseRun (steinerUnaryOriginalLateThinPhaseStart height input queue saved)
      (steinerUnaryOriginalLateThinPhaseRejected height graph tape requests .decoderShort unread saved)
      ((steinerUnaryOriginalLateThinPhaseRejectedClock height).eval (input.length+queue.length)) :=
  lateThinPhaseRejectRun height graph (List.ofFn bits++external) requests .decoderShort
    (Sum.inl ()::external.map (steinerGraphSeedWordSymbol ∘ some)) saved
    (steinerUnaryThinOriginalReplayMachine_decoderShort height graph bits external failed
      (encodeSteinerUnaryThinQueue (steinerUnaryLateThinReplayRows height graph (List.ofFn bits++external) [] requests)) saved)

end OnlineReachabilityPreservers
