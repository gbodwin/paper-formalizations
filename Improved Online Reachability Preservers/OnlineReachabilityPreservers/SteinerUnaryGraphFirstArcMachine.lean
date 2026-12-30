import OnlineReachabilityPreservers.SteinerForestScheduledLegEndpoints
import OnlineReachabilityPreservers.SteinerUnaryPathHeadMachine

/-! Compute a native shortest route and extract its first directed arc. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphFirstArcSymbol := SteinerGraphSeedStartSymbol
private abbrev GraphFirstArcWord := List GraphFirstArcSymbol
private abbrev GraphFirstArcRoute := steinerUnaryGraphShortestPathMachine
private abbrev GraphFirstArcRead := steinerUnaryPathHeadMachine

private instance : Fintype GraphFirstArcSymbol := GraphFirstArcRoute.Γk₀Fin
private instance : Fintype GraphFirstArcRoute.Λ := GraphFirstArcRoute.ΛFin
private instance : Fintype GraphFirstArcRoute.σ := GraphFirstArcRoute.σFin
private instance : Fintype GraphFirstArcRead.Λ := GraphFirstArcRead.ΛFin
private instance : Fintype GraphFirstArcRead.σ := GraphFirstArcRead.σFin

private inductive GraphFirstArcLabel where
  | route (state : GraphFirstArcRoute.Λ)
  | readHead (state : GraphFirstArcRead.Λ)
  | finish
  deriving Fintype

private abbrev GraphFirstArcRegister := GraphFirstArcRoute.σ × GraphFirstArcRead.σ
private abbrev GraphFirstArcCode := StackMachineTag.Program (Fin 34) GraphFirstArcSymbol GraphFirstArcLabel GraphFirstArcRegister
private def graphFirstArcInitial : GraphFirstArcRegister := (GraphFirstArcRoute.initialState,GraphFirstArcRead.initialState)

private def graphFirstArcRouteSlots : Fin 32 ↪ Fin 34 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 34 → ℕ) same)

private def graphFirstArcReadPorts : Fin 3 → Fin 34 := ![0,32,33]
private def graphFirstArcReadSlots : Fin 3 ↪ Fin 34 where
  toFun := graphFirstArcReadPorts
  inj' := by
    change ∀ a b : Fin 3, graphFirstArcReadPorts a=graphFirstArcReadPorts b → a=b
    decide

private def graphFirstArcRouteTag : StackMachineTag GraphFirstArcSymbol GraphFirstArcSymbol
    GraphFirstArcRoute.Λ GraphFirstArcLabel GraphFirstArcRoute.σ GraphFirstArcRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister reg := (reg,GraphFirstArcRead.initialState)
  readRegister := Prod.fst
  writeLabel := .route
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphFirstArcReadTag : StackMachineTag GraphFirstArcSymbol GraphFirstArcSymbol
    GraphFirstArcRead.Λ GraphFirstArcLabel GraphFirstArcRead.σ GraphFirstArcRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister reg := (GraphFirstArcRoute.initialState,reg)
  readRegister := Prod.snd
  writeLabel := .readHead
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphFirstArcProgram : GraphFirstArcLabel → GraphFirstArcCode
  | .route state => StackIndexEmbedding.statement graphFirstArcRouteSlots <|
      graphFirstArcRouteTag.returningStatement (.readHead GraphFirstArcRead.main) (GraphFirstArcRoute.m state)
  | .readHead state => StackIndexEmbedding.statement graphFirstArcReadSlots <|
      graphFirstArcReadTag.returningStatement .finish (GraphFirstArcRead.m state)
  | .finish => halt

/-- Run the actual original-graph route and then extract its first edge. -/
abbrev steinerUnaryGraphFirstArcMachine : FinTM2 where
  K := Fin 34
  k₀ := 5
  k₁ := 33
  Γ _ := GraphFirstArcSymbol
  Λ := GraphFirstArcLabel
  σ := GraphFirstArcRegister
  main := .route GraphFirstArcRoute.main
  initialState := graphFirstArcInitial
  m := graphFirstArcProgram

private abbrev GraphFirstArcHost := steinerUnaryGraphFirstArcMachine
private abbrev GraphFirstArcTapes := Fin 34 → GraphFirstArcWord
private def graphFirstArcTapes (live input answer : GraphFirstArcWord) : GraphFirstArcTapes :=
  fun port => if port=0 then live else if port=5 then input else if port=33 then answer else []
private def graphFirstArcCfg (label : Option GraphFirstArcLabel) (live input answer : GraphFirstArcWord) : GraphFirstArcHost.Cfg :=
  ⟨label,graphFirstArcInitial,graphFirstArcTapes live input answer⟩
private abbrev GraphFirstArcRun (first last : GraphFirstArcHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime GraphFirstArcHost.step first (some last) ticks

/-- Tape 33 holds the optional first row; tape zero holds every later row. -/
def steinerUnaryGraphFirstArcHalted (tail first : GraphFirstArcWord) : steinerUnaryGraphFirstArcMachine.Cfg :=
  graphFirstArcCfg none tail [] first

private def graphFirstArcThen {first middle last : GraphFirstArcHost.Cfg} {x y : ℕ}
    (before : GraphFirstArcRun first middle x) (after : GraphFirstArcRun middle last y) :
    GraphFirstArcRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem graphFirstArcRouteFrame (live initial : GraphFirstArcWord) (tapes : Fin 32 → GraphFirstArcWord)
    (active : ∀ i, tapes i = graphFirstArcTapes live initial [] (graphFirstArcRouteSlots i)) :
    StackIndexEmbedding.tapesAt graphFirstArcRouteSlots (fun i => (tapes i).map id) (fun _ => []) =
      graphFirstArcTapes live initial [] := by
  funext port
  by_cases low : port.val < 32
  · let i : Fin 32 := ⟨port.val,low⟩
    have eq : graphFirstArcRouteSlots i=port := Fin.ext rfl
    rw [← eq,StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 32) : graphFirstArcRouteSlots i≠port := by
      intro same
      apply low
      rw [← same]
      exact i.isLt
    have noLive : port≠0 := (outside 0).symm
    have noInput : port≠5 := (outside 5).symm
    simp only [StackIndexEmbedding.tapesAt_extra _ _ _ outside,graphFirstArcTapes,noLive,noInput,ite_false,ite_self]

private theorem graphFirstArcReadFrame (live answer : GraphFirstArcWord) (tapes : Fin 3 → GraphFirstArcWord)
    (active : ∀ i, tapes i = graphFirstArcTapes live [] answer (graphFirstArcReadSlots i)) :
    StackIndexEmbedding.tapesAt graphFirstArcReadSlots (fun i => (tapes i).map id) (fun _ => []) =
      graphFirstArcTapes live [] answer := by
  funext port
  by_cases used : ∃ i, graphFirstArcReadSlots i=port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 3) : graphFirstArcReadSlots i≠port := fun same => used ⟨i,same⟩
    have noLive : port≠0 := (outside 0).symm
    have noAnswer : port≠33 := (outside 2).symm
    simp only [StackIndexEmbedding.tapesAt_extra _ _ _ outside,graphFirstArcTapes,noLive,noAnswer,ite_false,ite_self]

private noncomputable def graphFirstArcRouteClock := steinerUnaryGraphShortestPathMachine_polytime.time

private noncomputable def graphFirstArcRouteRun {input output : GraphFirstArcWord}
    (run : TM2OutputsInTime GraphFirstArcRoute input (some output) (graphFirstArcRouteClock.eval input.length)) :
    GraphFirstArcRun (initList GraphFirstArcHost input)
      (graphFirstArcCfg (some (.readHead GraphFirstArcRead.main)) output [] []) (graphFirstArcRouteClock.eval input.length) := by
  let first := initList GraphFirstArcRoute input
  let last := haltList GraphFirstArcRoute output
  let next := GraphFirstArcLabel.readHead GraphFirstArcRead.main
  let mount := StackIndexEmbedding.mountedReturn graphFirstArcRouteSlots graphFirstArcRouteTag next (fun _ => [])
  have native := StackIndexEmbedding.mountedReturn_run graphFirstArcRouteSlots graphFirstArcRouteTag next (fun _ => [])
    (base := GraphFirstArcRoute.m) (host := graphFirstArcProgram) (fun _ => rfl) run
  have entered : mount first=initList GraphFirstArcHost input := by
    apply (Eq.trans ?_ (show graphFirstArcCfg (some (.route GraphFirstArcRoute.main)) [] input [] = _ by
      apply congrArg (fun t : GraphFirstArcTapes => (⟨some (.route GraphFirstArcRoute.main),graphFirstArcInitial,t⟩ :
        GraphFirstArcHost.Cfg))
      funext port
      fin_cases port <;> rfl))
    apply congrArg (fun t : GraphFirstArcTapes => (⟨some (.route GraphFirstArcRoute.main),graphFirstArcInitial,t⟩ :
      GraphFirstArcHost.Cfg))
    apply graphFirstArcRouteFrame [] input first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=graphFirstArcCfg (some next) output [] [] := by
    apply congrArg (fun t : GraphFirstArcTapes => (⟨some next,graphFirstArcInitial,t⟩ : GraphFirstArcHost.Cfg))
    apply graphFirstArcRouteFrame output [] last.stk
    intro i
    fin_cases i <;> rfl
  change GraphFirstArcRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private noncomputable def graphFirstArcReadRun (path : Option (List (ℕ × ℕ))) :
    let live := encodeSteinerUnaryScoredPathAnswer path
    let tail := encodeSteinerUnaryPathHeadRows ((path.getD []).drop 1)
    let answer := encodeSteinerUnaryPathHeadRows (path.bind List.head?).toList
    GraphFirstArcRun (graphFirstArcCfg (some (.readHead GraphFirstArcRead.main)) live [] [])
      (graphFirstArcCfg (some .finish) tail [] answer) (steinerUnaryPathHeadClock.eval live.length) := by
  intro live tail answer
  let first := initList GraphFirstArcRead live
  let last := steinerUnaryPathHeadHalted tail answer
  let mount := StackIndexEmbedding.mountedReturn graphFirstArcReadSlots graphFirstArcReadTag .finish (fun _ => [])
  have native := StackIndexEmbedding.mountedReturn_run graphFirstArcReadSlots graphFirstArcReadTag .finish (fun _ => [])
    (base := GraphFirstArcRead.m) (host := graphFirstArcProgram) (fun _ => rfl) (steinerUnaryPathHeadMachine_run path)
  have entered : mount first=graphFirstArcCfg (some (.readHead GraphFirstArcRead.main)) live [] [] := by
    apply congrArg (fun t : GraphFirstArcTapes => (⟨some (.readHead GraphFirstArcRead.main),graphFirstArcInitial,t⟩ :
      GraphFirstArcHost.Cfg))
    apply graphFirstArcReadFrame live [] first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=graphFirstArcCfg (some .finish) tail [] answer := by
    apply congrArg (fun t : GraphFirstArcTapes => (⟨some .finish,graphFirstArcInitial,t⟩ : GraphFirstArcHost.Cfg))
    apply graphFirstArcReadFrame tail answer last.stk
    intro i
    fin_cases i <;> rfl
  change GraphFirstArcRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

/-- Bound the route, its first-row extraction and the final halt. -/
noncomputable def steinerUnaryGraphFirstArcClock : Polynomial ℕ :=
  let P := graphFirstArcRouteClock
  let pathWidth := Polynomial.X+Polynomial.C (steinerFinTM2PushBound GraphFirstArcRoute)*P
  P+steinerUnaryPathHeadClock.comp pathWidth+Polynomial.C 1

private noncomputable def graphFirstArcFromRoute {input : GraphFirstArcWord} (path : Option (List (ℕ × ℕ)))
    (route : TM2OutputsInTime GraphFirstArcRoute input (some (encodeSteinerUnaryScoredPathAnswer path))
      (graphFirstArcRouteClock.eval input.length)) :
    let tail := encodeSteinerUnaryPathHeadRows ((path.getD []).drop 1)
    let answer := encodeSteinerUnaryPathHeadRows (path.bind List.head?).toList
    GraphFirstArcRun (initList GraphFirstArcHost input) (steinerUnaryGraphFirstArcHalted tail answer)
      (steinerUnaryGraphFirstArcClock.eval input.length) := by
  intro tail answer
  have read := graphFirstArcReadRun path
  have finish : GraphFirstArcRun (graphFirstArcCfg (some .finish) tail [] answer)
      (steinerUnaryGraphFirstArcHalted tail answer) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have both := graphFirstArcThen (graphFirstArcThen (graphFirstArcRouteRun route) read) finish
  have width := steinerFinTM2OutputLength_le GraphFirstArcRoute route
  refine ⟨both.toEvalsTo,both.steps_le_m.trans ?_⟩
  simp only [steinerUnaryGraphFirstArcClock,steinerUnaryPathHeadClock,Polynomial.eval_add,Polynomial.eval_comp,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

private noncomputable def graphFirstArcCertifiedRoute {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    let input := encodeSteinerUnaryGraphShortestPath rows source target
    TM2OutputsInTime GraphFirstArcRoute input (some (steinerUnaryGraphShortestPathAnswer rows source target))
      (graphFirstArcRouteClock.eval input.length) := by
  have route := steinerUnaryGraphShortestPathMachine_polytime.outputsFun ⟨n,rows,source,target⟩
  change TM2OutputsInTime GraphFirstArcRoute ((encodeSteinerUnaryGraphShortestPath rows source target).map id)
    (some ((steinerUnaryGraphShortestPathAnswer rows source target).map id))
    (graphFirstArcRouteClock.eval (encodeSteinerUnaryGraphShortestPath rows source target).length) at route
  simpa only [List.map_id] using route

/-- From an ordered original adjacency list and a directed demand, emit the exact first shortest-path edge. -/
noncomputable def steinerUnaryGraphFirstArcMachine_run {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    let input := encodeSteinerUnaryGraphShortestPath rows source target
    let path := (steinerShortestPathFromHopColumn rows (fun v => hops rows.toFinset v target) source target).map
      (List.map steinerUnaryArcValues)
    let tail := encodeSteinerUnaryPathHeadRows ((path.getD []).drop 1)
    let answer := encodeSteinerUnaryPathHeadRows (path.bind List.head?).toList
    GraphFirstArcRun (initList GraphFirstArcHost input) (steinerUnaryGraphFirstArcHalted tail answer)
      (steinerUnaryGraphFirstArcClock.eval input.length) :=
  graphFirstArcFromRoute _ (graphFirstArcCertifiedRoute rows source target)

/-- On canonical adjacency rows and a component root demand, the native first row is exactly the formal connector. -/
noncomputable def steinerUnaryGraphFirstArcMachine_run_component {n : ℕ} (G : Arcs (Fin n)) (source : Fin n) :
    let root := componentLabel G source
    let input := encodeSteinerUnaryGraphShortestPath (steinerPresentArcQueries G) source root
    let path := (routePath G source root).map (List.map steinerUnaryArcValues)
    let tail := encodeSteinerUnaryPathHeadRows ((path.getD []).drop 1)
    let answer := encodeSteinerUnaryPathHeadRows ((steinerSccInTreeArc G source).toList.map steinerUnaryArcValues)
    GraphFirstArcRun (initList GraphFirstArcHost input) (steinerUnaryGraphFirstArcHalted tail answer)
      (steinerUnaryGraphFirstArcClock.eval input.length) := by
  intro root input path tail answer
  have native := graphFirstArcCertifiedRoute (steinerPresentArcQueries G) source root
  rw [steinerUnaryGraphShortestPathAnswer_canonical] at native
  have run := graphFirstArcFromRoute path native
  have head : (path.bind List.head?).toList = (steinerSccInTreeArc G source).toList.map steinerUnaryArcValues := by
    simp only [path,steinerSccInTreeArc,root]
    cases routePath G source (componentLabel G source) with
    | none => rfl
    | some rows => cases rows <;> rfl
  rw [head] at run
  exact run

end OnlineReachabilityPreservers
