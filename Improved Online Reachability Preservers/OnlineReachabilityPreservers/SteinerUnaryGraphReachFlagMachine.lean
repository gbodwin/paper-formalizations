import OnlineReachabilityPreservers.SteinerUnaryGraphShortestPathMachine
import OnlineReachabilityPreservers.SteinerStackOutputSize
import OnlineReachabilityPreservers.SteinerStackTagging

/-! Read reachability from the success boundary of the native original-graph route. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphReachFlagSymbol := SteinerGraphSeedStartSymbol
private abbrev GraphReachFlagWord := List GraphReachFlagSymbol
private abbrev GraphReachFlagRoute := steinerUnaryGraphShortestPathMachine

private instance : Fintype GraphReachFlagSymbol := GraphReachFlagRoute.Γk₀Fin
private instance : Fintype GraphReachFlagRoute.Λ := GraphReachFlagRoute.ΛFin
private instance : Fintype GraphReachFlagRoute.σ := GraphReachFlagRoute.σFin

private inductive GraphReachFlagLabel where
  | route (state : GraphReachFlagRoute.Λ)
  | inspect | drain
  deriving Fintype

private abbrev GraphReachFlagRegister := Option GraphReachFlagSymbol × GraphReachFlagRoute.σ
private abbrev GraphReachFlagCode := StackMachineTag.Program (Fin 32) GraphReachFlagSymbol
  GraphReachFlagLabel GraphReachFlagRegister

private def graphReachFlagInitial : GraphReachFlagRegister := (none,GraphReachFlagRoute.initialState)
private def graphReachFlagRead (_ : GraphReachFlagRegister) (seen : Option GraphReachFlagSymbol) :
    GraphReachFlagRegister := (seen,GraphReachFlagRoute.initialState)

/-- A single symbol records whether the directed query is reachable. -/
def encodeSteinerUnaryGraphReachFlag (reached : Bool) : GraphReachFlagWord :=
  [steinerGraphSeedWordSymbol (some reached)]

private def graphReachFlagTag : StackMachineTag GraphReachFlagSymbol GraphReachFlagSymbol
    GraphReachFlagRoute.Λ GraphReachFlagLabel GraphReachFlagRoute.σ GraphReachFlagRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,s)
  readRegister := Prod.snd
  writeLabel := .route
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphReachFlagProgram : GraphReachFlagLabel → GraphReachFlagCode
  | .route state => graphReachFlagTag.returningStatement .inspect (GraphReachFlagRoute.m state)
  | .inspect =>
      pop 0 graphReachFlagRead <|
        push 1 (fun r => steinerGraphSeedWordSymbol (some r.1.isSome)) <|
          branch (fun r => r.1.isSome)
            (load (fun _ => graphReachFlagInitial) (goto fun _ => .drain))
            (load (fun _ => graphReachFlagInitial) halt)
  | .drain =>
      pop 0 graphReachFlagRead <|
        branch (fun r => r.1.isSome)
          (load (fun _ => graphReachFlagInitial) (goto fun _ => .drain))
          (load (fun _ => graphReachFlagInitial) halt)

/-- Test a directed demand on one original unary graph, including a diagonal demand. -/
abbrev steinerUnaryGraphReachFlagMachine : FinTM2 where
  K := Fin 32
  k₀ := 5
  k₁ := 1
  Γ _ := GraphReachFlagSymbol
  Λ := GraphReachFlagLabel
  σ := GraphReachFlagRegister
  m := graphReachFlagProgram
  main := .route GraphReachFlagRoute.main
  initialState := graphReachFlagInitial

private abbrev GraphReachFlagHost := steinerUnaryGraphReachFlagMachine
private abbrev GraphReachFlagTapes := Fin 32 → GraphReachFlagWord
private def graphReachFlagTapes (live raw answer : GraphReachFlagWord) : GraphReachFlagTapes :=
  fun port => if port=0 then live else if port=5 then raw else if port=1 then answer else []
private def graphReachFlagCfg (label : Option GraphReachFlagLabel) (live raw answer : GraphReachFlagWord) :
    GraphReachFlagHost.Cfg := ⟨label,graphReachFlagInitial,graphReachFlagTapes live raw answer⟩
private abbrev GraphReachFlagRun (first last : GraphReachFlagHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime GraphReachFlagHost.step first (some last) ticks

private theorem graphReachFlagSetLive (live raw answer word : GraphReachFlagWord) :
    Function.update (graphReachFlagTapes live raw answer) 0 word = graphReachFlagTapes word raw answer := by
  funext port
  by_cases same : port=0
  · subst port
    rfl
  · simp [graphReachFlagTapes,same]

private theorem graphReachFlagSetAnswer (live raw answer word : GraphReachFlagWord) :
    Function.update (graphReachFlagTapes live raw answer) 1 word = graphReachFlagTapes live raw word := by
  funext port
  by_cases same : port=1
  · subst port
    rfl
  · simp [graphReachFlagTapes,same]

private def graphReachFlagOne {first last : GraphReachFlagHost.Cfg} (step : GraphReachFlagHost.step first=some last) :
    GraphReachFlagRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def graphReachFlagThen {first middle last : GraphReachFlagHost.Cfg} {x y : ℕ}
    (before : GraphReachFlagRun first middle x) (after : GraphReachFlagRun middle last y) :
    GraphReachFlagRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem graphReachFlagHalt (answer : GraphReachFlagWord) :
    haltList GraphReachFlagHost answer = graphReachFlagCfg none [] [] answer := by
  apply congrArg (fun t : GraphReachFlagTapes => (⟨none,graphReachFlagInitial,t⟩ : GraphReachFlagHost.Cfg))
  funext port
  fin_cases port <;> rfl

private def graphReachFlagDrain (pending answer : GraphReachFlagWord) :
    GraphReachFlagRun (graphReachFlagCfg (some .drain) pending [] answer)
      (haltList GraphReachFlagHost answer) (pending.length+1) := by
  induction pending with
  | nil =>
    rw [graphReachFlagHalt]
    apply graphReachFlagOne
    change some (⟨none,graphReachFlagInitial,Function.update (graphReachFlagTapes [] [] answer) 0 []⟩ :
      GraphReachFlagHost.Cfg) = _
    rw [graphReachFlagSetLive]
    rfl
  | cons head rest ih =>
    have move : GraphReachFlagRun (graphReachFlagCfg (some .drain) (head::rest) [] answer)
        (graphReachFlagCfg (some .drain) rest [] answer) 1 := by
      apply graphReachFlagOne
      change some (⟨some .drain,graphReachFlagInitial,Function.update (graphReachFlagTapes (head::rest) [] answer) 0 rest⟩ :
        GraphReachFlagHost.Cfg) = _
      rw [graphReachFlagSetLive]
      rfl
    have all := graphReachFlagThen move ih
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by simp only [List.length_cons]; omega)⟩

private def graphReachFlagInspect (pending : GraphReachFlagWord) :
    GraphReachFlagRun (graphReachFlagCfg (some .inspect) pending [] [])
      (haltList GraphReachFlagHost (encodeSteinerUnaryGraphReachFlag (!pending.isEmpty))) (pending.length+1) := by
  cases pending with
  | nil =>
    rw [graphReachFlagHalt]
    apply graphReachFlagOne
    change some (⟨none,graphReachFlagInitial,Function.update
      (Function.update (graphReachFlagTapes [] [] []) 0 []) 1 (encodeSteinerUnaryGraphReachFlag false)⟩ :
      GraphReachFlagHost.Cfg) = _
    rw [graphReachFlagSetLive,graphReachFlagSetAnswer]
    rfl
  | cons head rest =>
    let answer := encodeSteinerUnaryGraphReachFlag true
    have move : GraphReachFlagRun (graphReachFlagCfg (some .inspect) (head::rest) [] [])
        (graphReachFlagCfg (some .drain) rest [] answer) 1 := by
      apply graphReachFlagOne
      change some (⟨some .drain,graphReachFlagInitial,Function.update
        (Function.update (graphReachFlagTapes (head::rest) [] []) 0 rest) 1 answer⟩ : GraphReachFlagHost.Cfg) = _
      rw [graphReachFlagSetLive,graphReachFlagSetAnswer]
      rfl
    have all := graphReachFlagThen move (graphReachFlagDrain rest answer)
    change GraphReachFlagRun _ (haltList GraphReachFlagHost answer) _
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by simp only [List.length_cons]; omega)⟩

private noncomputable def graphReachFlagRouteClock := steinerUnaryGraphShortestPathMachine_polytime.time

/-- The native route and cleanup cost a polynomial in the raw query word length. -/
noncomputable def steinerUnaryGraphReachFlagClock : Polynomial ℕ :=
  let P := graphReachFlagRouteClock
  P+Polynomial.X+Polynomial.C (steinerFinTM2PushBound GraphReachFlagRoute)*P+Polynomial.C 1

private noncomputable def graphReachFlagFromRoute {input output : GraphReachFlagWord}
    (route : TM2OutputsInTime GraphReachFlagRoute input (some output) (graphReachFlagRouteClock.eval input.length)) :
    GraphReachFlagRun (initList GraphReachFlagHost input)
      (haltList GraphReachFlagHost (encodeSteinerUnaryGraphReachFlag (!output.isEmpty)))
      (steinerUnaryGraphReachFlagClock.eval input.length) := by
  let first := initList GraphReachFlagRoute input
  let last := haltList GraphReachFlagRoute output
  let mount := graphReachFlagTag.returningConfiguration (K := Fin 32) .inspect
  have native := graphReachFlagTag.evaluationReturning .inspect (base := GraphReachFlagRoute.m)
    (host := graphReachFlagProgram) (fun _ => rfl) route
  have entered : mount first = initList GraphReachFlagHost input := by
    apply congrArg (fun t : GraphReachFlagTapes =>
      (⟨some (.route GraphReachFlagRoute.main),graphReachFlagInitial,t⟩ : GraphReachFlagHost.Cfg))
    funext port
    change (first.stk port).map id = _
    rw [List.map_id]
    rfl
  have returned : mount last = graphReachFlagCfg (some .inspect) output [] [] := by
    apply congrArg (fun t : GraphReachFlagTapes => (⟨some .inspect,graphReachFlagInitial,t⟩ : GraphReachFlagHost.Cfg))
    funext port
    change (last.stk port).map id = _
    rw [List.map_id]
    fin_cases port <;> rfl
  change GraphReachFlagRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  have all := graphReachFlagThen native (graphReachFlagInspect output)
  have size := steinerFinTM2OutputLength_le GraphReachFlagRoute route
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [steinerUnaryGraphReachFlagClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- The answer is true exactly when the source can reach the target, even by an empty walk. -/
theorem steinerUnaryGraphReachFlag_answer {n : ℕ} (graph : List (Fin n × Fin n)) (source target : Fin n) :
    Bool.not (steinerUnaryGraphShortestPathAnswer graph source target).isEmpty =
      decide (source ∈ reaches graph.toFinset target) := by
  rcases steinerUnaryGraphShortestPathAnswer_spec graph source target with ⟨empty,absent⟩ | ⟨path,present,walk,_⟩
  · have missing : source ∉ reaches graph.toFinset target := fun reached => absent (mem_reaches.mp reached)
    simp [empty,missing]
  · have reached : source ∈ reaches graph.toFinset target := mem_reaches.mpr walk.1.reachable
    simp [present,encodeSteinerUnaryScoredPathAnswer,reached]

/-- Test reachability from the complete original graph and a typed source-target pair. -/
noncomputable def steinerUnaryGraphReachFlagMachine_run {n : ℕ} (graph : List (Fin n × Fin n)) (source target : Fin n) :
    let input := encodeSteinerUnaryGraphShortestPath graph source target
    let output := encodeSteinerUnaryGraphReachFlag (decide (source ∈ reaches graph.toFinset target))
    TM2OutputsInTime GraphReachFlagHost input (some output) (steinerUnaryGraphReachFlagClock.eval input.length) := by
  intro input output
  have route := steinerUnaryGraphShortestPathMachine_polytime.outputsFun ⟨n,graph,source,target⟩
  change TM2OutputsInTime GraphReachFlagRoute ((encodeSteinerUnaryGraphShortestPath graph source target).map id)
    (some ((steinerUnaryGraphShortestPathAnswer graph source target).map id))
    (graphReachFlagRouteClock.eval (encodeSteinerUnaryGraphShortestPath graph source target).length) at route
  simp only [List.map_id] at route
  have run := graphReachFlagFromRoute route
  rw [steinerUnaryGraphReachFlag_answer graph source target] at run
  exact run

end OnlineReachabilityPreservers
