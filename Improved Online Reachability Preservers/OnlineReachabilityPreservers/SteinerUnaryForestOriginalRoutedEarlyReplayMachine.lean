import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRoutedEarlyPrepareMachine
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalEarlyInputMachine

/-! Run early replay from the original arrival stream and keep the late data for the next phase. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev RoutedReplaySymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev RoutedReplayWord := List RoutedReplaySymbol
private abbrev RoutedReplayRoute := steinerUnaryForestOriginalRoutedInputMachine
private abbrev RoutedReplayPrepare := steinerUnaryForestOriginalRoutedEarlyPrepareMachine
private abbrev RoutedReplayEarly (height : ℕ) := steinerUnaryForestOriginalEarlyInputMachine height
private abbrev RoutedReplayEarlyLabel := (RoutedReplayEarly 0).Λ
private abbrev RoutedReplayEarlyRegister := (RoutedReplayEarly 0).σ

/-- The exact purchase graph after each accepted early request in the original trace. -/
noncomputable def steinerForestOriginalRoutedEarlyPurchases {n : ℕ} (height : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) : List (Arcs (Fin n)) :=
  steinerForestOriginalEarlyReplayPurchases height graph [] tape ∅ ((distinctNonselfTrace arrivals).take (steinerEarlyCutoff n))

private instance : Fintype RoutedReplaySymbol := RoutedReplayRoute.Γk₀Fin
private instance : Fintype RoutedReplayRoute.Λ := RoutedReplayRoute.ΛFin
private instance : Fintype RoutedReplayRoute.σ := RoutedReplayRoute.σFin
private instance : Fintype RoutedReplayPrepare.Λ := RoutedReplayPrepare.ΛFin
private instance : Fintype RoutedReplayPrepare.σ := RoutedReplayPrepare.σFin
private instance : Fintype RoutedReplayEarlyLabel := (RoutedReplayEarly 0).ΛFin
private instance : Fintype RoutedReplayEarlyRegister := (RoutedReplayEarly 0).σFin

private inductive RoutedReplayLabel where
  | route (label : RoutedReplayRoute.Λ)
  | prepare (label : RoutedReplayPrepare.Λ)
  | early (label : RoutedReplayEarlyLabel)
  | finish
  deriving Fintype

private abbrev RoutedReplayRegister := RoutedReplayRoute.σ × RoutedReplayPrepare.σ × RoutedReplayEarlyRegister
private abbrev RoutedReplayCode :=
  StackMachineTag.Program (Fin 119) RoutedReplaySymbol RoutedReplayLabel RoutedReplayRegister
private def routedReplayInitial : RoutedReplayRegister :=
  (RoutedReplayRoute.initialState,RoutedReplayPrepare.initialState,(RoutedReplayEarly 0).initialState)
private def routedReplayRouteEntry : RoutedReplayLabel := .route RoutedReplayRoute.main
private def routedReplayPrepareEntry : RoutedReplayLabel := .prepare RoutedReplayPrepare.main
private def routedReplayEarlyEntry : RoutedReplayLabel := .early (RoutedReplayEarly 0).main
private def routedReplayRouteSlots : Fin 17 ↪ Fin 119 := Fin.castLEEmb (by decide)
private def routedReplayEarlySlots : Fin 114 ↪ Fin 119 := Fin.castLEEmb (by decide)

private def routedReplayPrepareSlots : Fin 6 ↪ Fin 119 where
  toFun j := ⟨if j = 0 then 0 else 113+j.val,by have sn := j.isLt; split <;> omega⟩
  inj' := by
    intro a b same
    have values := congrArg Fin.val same
    change (if a = 0 then 0 else 113+a.val) = (if b = 0 then 0 else 113+b.val) at values
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [ha,hb,ite_true,ite_false] at values
    · exact ha.trans hb.symm
    · omega
    · omega
    · exact Fin.ext (by omega)

private def routedReplayRouteTag : StackMachineTag RoutedReplaySymbol RoutedReplaySymbol
    RoutedReplayRoute.Λ RoutedReplayLabel RoutedReplayRoute.σ RoutedReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .route
  writeRegister r := (r,routedReplayInitial.2)
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def routedReplayPrepareTag : StackMachineTag RoutedReplaySymbol RoutedReplaySymbol
    RoutedReplayPrepare.Λ RoutedReplayLabel RoutedReplayPrepare.σ RoutedReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .prepare
  writeRegister r := (routedReplayInitial.1,r,routedReplayInitial.2.2)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def routedReplayEarlyTag : StackMachineTag RoutedReplaySymbol RoutedReplaySymbol
    RoutedReplayEarlyLabel RoutedReplayLabel RoutedReplayEarlyRegister RoutedReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .early
  writeRegister r := (routedReplayInitial.1,routedReplayInitial.2.1,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def routedReplayProgram (height : ℕ) : RoutedReplayLabel → RoutedReplayCode
  | .route label => StackIndexEmbedding.statement routedReplayRouteSlots
      (routedReplayRouteTag.returningStatement routedReplayPrepareEntry (RoutedReplayRoute.m label))
  | .prepare label => StackIndexEmbedding.statement routedReplayPrepareSlots
      (routedReplayPrepareTag.returningStatement routedReplayEarlyEntry (RoutedReplayPrepare.m label))
  | .early label => StackIndexEmbedding.statement routedReplayEarlySlots
      (routedReplayEarlyTag.returningStatement .finish ((RoutedReplayEarly height).m label))
  | .finish => TM2.Stmt.halt

/-- Initialize, route, and replay the exact early trace from one original input word. -/
abbrev steinerUnaryForestOriginalRoutedEarlyReplayMachine (height : ℕ) : FinTM2 where
  K := Fin 119
  k₀ := 0
  k₁ := 0
  Γ _ := RoutedReplaySymbol
  Λ := RoutedReplayLabel
  main := routedReplayRouteEntry
  σ := RoutedReplayRegister
  initialState := routedReplayInitial
  m := routedReplayProgram height

private abbrev RoutedReplayHost := steinerUnaryForestOriginalRoutedEarlyReplayMachine
private def routedReplayTapes (live context phases following : RoutedReplayWord) : Fin 119 → RoutedReplayWord :=
  fun k => if k = 0 then live else if k = 114 then context else if k = 115 then phases else if k = 117 then following else []

/-- The early purchase trace is live. The original context, phase flags, and late remainder remain archived. -/
noncomputable def steinerForestOriginalRoutedEarlyReplayTapes {n : ℕ} (height : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) : Fin 119 → RoutedReplayWord :=
  let frame := (steinerForestOriginalRoutedEarlyFrame graph arrivals tape).val
  let prepared := steinerForestOriginalRoutedEarlyPreparedTapes frame
  routedReplayTapes (steinerForestOriginalEarlyTraceWord (steinerForestOriginalRoutedEarlyPurchases height graph arrivals tape))
    (prepared 1) (prepared 2) (prepared 4)

private def routedReplayCfg (height : ℕ) (label : Option RoutedReplayLabel) (live context phases following : RoutedReplayWord) :
    (RoutedReplayHost height).Cfg :=
  ⟨label,routedReplayInitial,routedReplayTapes live context phases following⟩

private abbrev RoutedReplayRun (height : ℕ) (first last : (RoutedReplayHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (RoutedReplayHost height).step first (some last) ticks

private def routedReplayThen {height : ℕ} {first middle last : (RoutedReplayHost height).Cfg} {x y : ℕ}
    (before : RoutedReplayRun height first middle x) (after : RoutedReplayRun height middle last y) :
    RoutedReplayRun height first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem routedReplaySetLive (live context phases following word : RoutedReplayWord) :
    Function.update (routedReplayTapes live context phases following) 0 word = routedReplayTapes word context phases following := by
  funext k
  by_cases zero : k = 0 <;> simp [routedReplayTapes,zero]

private theorem routedReplayBlank (word : RoutedReplayWord) :
    routedReplayTapes word [] [] [] = fun k => if k = 0 then word else [] := by
  funext k
  simp [routedReplayTapes]

private def routedReplayConfigAt {K L R : Type} [DecidableEq K] (port : K) (register : R)
    (label : Option L) (word : RoutedReplayWord) : TM2.Cfg (fun _ : K => RoutedReplaySymbol) L R :=
  ⟨label,register,fun k => if k = port then word else []⟩

private noncomputable def routedReplayMountSingle {K L R : Type} [DecidableEq K]
    (height : ℕ) (slot : K ↪ Fin 119) (port : K) (atZero : slot port = 0)
    (base : L → StackMachineTag.Program K RoutedReplaySymbol L R)
    (tag : StackMachineTag RoutedReplaySymbol RoutedReplaySymbol L RoutedReplayLabel R RoutedReplayRegister)
    (write : tag.writeSymbol = id) (childEntry : L) (childRegister : R)
    (register : tag.writeRegister childRegister = routedReplayInitial) (ret : RoutedReplayLabel)
    (on : ∀ label, routedReplayProgram height (tag.writeLabel label) =
      StackIndexEmbedding.statement slot (tag.returningStatement ret (base label)))
    (context phases following : RoutedReplayWord) (vacant : ∀ k, routedReplayTapes [] context phases following (slot k) = [])
    {input output : RoutedReplayWord} {ticks : ℕ}
    (run : EvalsToInTime (TM2.step base) (routedReplayConfigAt port childRegister (some childEntry) input)
      (some (routedReplayConfigAt port childRegister none output)) ticks) :
    RoutedReplayRun height (routedReplayCfg height (some (tag.writeLabel childEntry)) input context phases following)
      (routedReplayCfg height (some ret) output context phases following) ticks := by
  let extra := routedReplayTapes [] context phases following
  have start := StackIndexEmbedding.mountedReturn_singleton slot tag ret extra vacant write
    (routedReplayConfigAt port childRegister (some childEntry) input) port input (tag.writeLabel childEntry)
    routedReplayInitial rfl register (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton slot tag ret extra vacant write
    (routedReplayConfigAt port childRegister none output) port output ret routedReplayInitial rfl register (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run slot tag ret extra on run
  rw [start,stop,atZero] at lifted
  change RoutedReplayRun height _ _ ticks at lifted
  simpa only [extra,routedReplayCfg,routedReplaySetLive] using lifted

private theorem routedReplayPreparedShape (frame : SteinerForestOriginalRoutedEarlyFrame) :
    StackIndexEmbedding.tapesAt routedReplayPrepareSlots (steinerForestOriginalRoutedEarlyPreparedTapes frame)
      (routedReplayTapes [] [] [] []) =
      routedReplayTapes (steinerForestOriginalRoutedEarlyReplayInput frame)
        (steinerForestOriginalRoutedEarlyPreparedTapes frame 1) (steinerForestOriginalRoutedEarlyPreparedTapes frame 2)
        (steinerForestOriginalRoutedEarlyPreparedTapes frame 4) := by
  funext k
  by_cases used : ∃ j, routedReplayPrepareSlots j = k
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases j <;> rfl
  · have away (j : Fin 6) : routedReplayPrepareSlots j ≠ k := fun same => used ⟨j,same⟩
    have notZero : k ≠ 0 := (away 0).symm
    have notContext : k ≠ 114 := (away 1).symm
    have notPhases : k ≠ 115 := (away 2).symm
    have notFollowing : k ≠ 117 := (away 4).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ away]
    simp [routedReplayTapes,notZero,notContext,notPhases,notFollowing]

private noncomputable def routedReplayMountPrepare (height : ℕ) {n : ℕ}
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let input := steinerForestOriginalRoutedInputAnswer graph arrivals tape
    let frame := (steinerForestOriginalRoutedEarlyFrame graph arrivals tape).val
    let prepared := steinerForestOriginalRoutedEarlyPreparedTapes frame
    RoutedReplayRun height (routedReplayCfg height (some routedReplayPrepareEntry) input [] [] [])
      (routedReplayCfg height (some routedReplayEarlyEntry) (steinerForestOriginalRoutedEarlyReplayInput frame)
        (prepared 1) (prepared 2) (prepared 4)) (3*input.length) := by
  intro input frame prepared
  let extra := routedReplayTapes [] [] [] []
  let result : RoutedReplayPrepare.Cfg := ⟨none,none,prepared⟩
  have start := StackIndexEmbedding.mountedReturn_singleton routedReplayPrepareSlots routedReplayPrepareTag
    routedReplayEarlyEntry extra (fun _ => by simp [extra,routedReplayTapes]) rfl (initList RoutedReplayPrepare input) 0 input
    routedReplayPrepareEntry routedReplayInitial rfl rfl (fun _ => rfl)
  have stop : StackIndexEmbedding.mountedReturn routedReplayPrepareSlots routedReplayPrepareTag routedReplayEarlyEntry extra result =
      routedReplayCfg height (some routedReplayEarlyEntry) (steinerForestOriginalRoutedEarlyReplayInput frame)
        (prepared 1) (prepared 2) (prepared 4) := by
    apply congrArg (TM2.Cfg.mk (some routedReplayEarlyEntry) routedReplayInitial)
    change StackIndexEmbedding.tapesAt routedReplayPrepareSlots (fun j => (prepared j).map id) extra = _
    simp only [List.map_id]
    exact routedReplayPreparedShape frame
  have run := StackIndexEmbedding.mountedReturn_run routedReplayPrepareSlots routedReplayPrepareTag routedReplayEarlyEntry extra
    (base := RoutedReplayPrepare.m) (host := routedReplayProgram height) (fun _ => rfl)
    (steinerUnaryForestOriginalRoutedEarlyPrepareMachine_run_routed graph arrivals tape)
  change RoutedReplayRun height
    (StackIndexEmbedding.mountedReturn routedReplayPrepareSlots routedReplayPrepareTag routedReplayEarlyEntry extra
      (initList RoutedReplayPrepare input))
    (StackIndexEmbedding.mountedReturn routedReplayPrepareSlots routedReplayPrepareTag routedReplayEarlyEntry extra result)
    (3*input.length) at run
  rw [start,stop] at run
  simpa only [show routedReplayPrepareSlots 0 = 0 by rfl,extra,routedReplayCfg,routedReplaySetLive] using run

private theorem routedReplayEarlyVacant (context phases following : RoutedReplayWord) (k : Fin 114) :
    routedReplayTapes [] context phases following (routedReplayEarlySlots k) = [] := by
  have bounded : (routedReplayEarlySlots k).val < 114 := k.isLt
  have excludes (i : Fin 119) (high : 114 ≤ i.val) : routedReplayEarlySlots k ≠ i := by
    intro same
    rw [same] at bounded
    omega
  simp [routedReplayTapes,excludes 114 (by decide),excludes 115 (by decide),excludes 117 (by decide)]

private noncomputable def routedReplayInputSize : Polynomial ℕ :=
  Polynomial.C 3*Polynomial.X^2+Polynomial.C 4*Polynomial.X+Polynomial.C 12

/-- The composed native clock uses only the original input length at fixed height. -/
noncomputable def steinerUnaryForestOriginalRoutedEarlyReplayClock (height : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalRoutedInputClock+Polynomial.C 3*routedReplayInputSize+
    (steinerUnaryForestOriginalEarlyInputClock height).comp routedReplayInputSize+Polynomial.C 1

private theorem routedReplayEvalMono (clock : Polynomial ℕ) : Monotone clock.eval := by
  intro x y ordered
  change clock.eval x ≤ clock.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered _)

/-- The original graph, finite tape and all arrivals give the exact early purchase trace and preserved late data. -/
noncomputable def steinerUnaryForestOriginalRoutedEarlyReplayMachine_run {n : ℕ} (height : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerForestOriginalReplayContextSetup graph tape arrivals
    EvalsToInTime (steinerUnaryForestOriginalRoutedEarlyReplayMachine height).step
      (initList (steinerUnaryForestOriginalRoutedEarlyReplayMachine height) input)
      (some ⟨none,routedReplayInitial,steinerForestOriginalRoutedEarlyReplayTapes height graph arrivals tape⟩)
      ((steinerUnaryForestOriginalRoutedEarlyReplayClock height).eval input.length) := by
  intro input
  let selected := (distinctNonselfTrace arrivals).take (steinerEarlyCutoff n)
  let routed := steinerForestOriginalRoutedInputAnswer graph arrivals tape
  let frame := (steinerForestOriginalRoutedEarlyFrame graph arrivals tape).val
  let prepared := steinerForestOriginalRoutedEarlyPreparedTapes frame
  let live := steinerForestOriginalRoutedEarlyReplayInput frame
  let purchases := steinerForestOriginalEarlyTraceWord (steinerForestOriginalRoutedEarlyPurchases height graph arrivals tape)
  have inputEq : live = encodeSteinerForestOriginalReplayContextSetup graph tape selected :=
    (steinerForestOriginalRoutedEarlyFrame graph arrivals tape).property.2.2
  have routedEq : encodeSteinerForestOriginalRoutedEarlyFrame frame = routed :=
    (steinerForestOriginalRoutedEarlyFrame graph arrivals tape).property.2.1
  have route := routedReplayMountSingle height routedReplayRouteSlots 0 rfl RoutedReplayRoute.m routedReplayRouteTag rfl
    RoutedReplayRoute.main RoutedReplayRoute.initialState rfl routedReplayPrepareEntry (fun _ => rfl) [] [] []
    (fun _ => by simp [routedReplayTapes]) (steinerUnaryForestOriginalRoutedInputMachine_run graph arrivals tape)
  have prepare := routedReplayMountPrepare height graph arrivals tape
  have replay := routedReplayMountSingle height routedReplayEarlySlots 0 rfl (RoutedReplayEarly height).m routedReplayEarlyTag rfl
    (RoutedReplayEarly height).main (RoutedReplayEarly height).initialState rfl .finish (fun _ => rfl)
    (prepared 1) (prepared 2) (prepared 4) (routedReplayEarlyVacant _ _ _)
    (steinerUnaryForestOriginalEarlyInputMachine_run height graph selected tape)
  change RoutedReplayRun height (routedReplayCfg height (some routedReplayEarlyEntry)
    (encodeSteinerForestOriginalReplayContextSetup graph tape selected) (prepared 1) (prepared 2) (prepared 4))
    (routedReplayCfg height (some .finish) purchases (prepared 1) (prepared 2) (prepared 4))
    ((steinerUnaryForestOriginalEarlyInputClock height).eval (encodeSteinerForestOriginalReplayContextSetup graph tape selected).length) at replay
  rw [← inputEq] at replay
  have finish : RoutedReplayRun height (routedReplayCfg height (some .finish) purchases (prepared 1) (prepared 2) (prepared 4))
      (routedReplayCfg height none purchases (prepared 1) (prepared 2) (prepared 4)) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have joined := routedReplayThen (routedReplayThen (routedReplayThen route prepare) replay) finish
  have begin : routedReplayCfg height (some routedReplayRouteEntry) input [] [] [] = initList (RoutedReplayHost height) input :=
    congrArg (TM2.Cfg.mk (some routedReplayRouteEntry) routedReplayInitial) (routedReplayBlank input)
  change RoutedReplayRun height (routedReplayCfg height (some routedReplayRouteEntry) input [] [] [])
    ⟨none,routedReplayInitial,steinerForestOriginalRoutedEarlyReplayTapes height graph arrivals tape⟩
    (steinerUnaryForestOriginalRoutedInputClock.eval input.length+3*routed.length+
      (steinerUnaryForestOriginalEarlyInputClock height).eval live.length+1) at joined
  rw [begin] at joined
  have routeBound : routed.length ≤ routedReplayInputSize.eval input.length := by
    simp only [routedReplayInputSize,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    exact steinerForestOriginalRoutedInputAnswer_length_le graph arrivals tape
  have inputBound : live.length ≤ routed.length := by
    have bound := steinerForestOriginalRoutedEarlyReplayInput_length_le frame
    rwa [routedEq] at bound
  have earlyClock := routedReplayEvalMono (steinerUnaryForestOriginalEarlyInputClock height) (inputBound.trans routeBound)
  change (steinerUnaryForestOriginalEarlyInputClock height).eval live.length ≤
    (steinerUnaryForestOriginalEarlyInputClock height).eval (routedReplayInputSize.eval input.length) at earlyClock
  refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestOriginalRoutedEarlyReplayClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_C]
  omega

end OnlineReachabilityPreservers
