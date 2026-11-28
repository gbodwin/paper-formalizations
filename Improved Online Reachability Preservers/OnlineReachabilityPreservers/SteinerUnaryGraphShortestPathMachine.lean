import OnlineReachabilityPreservers.SteinerUnaryGraphArcScoresMachine
import OnlineReachabilityPreservers.SteinerUnaryScoredPathMachine

/-! Compute an exact shortest path from the original directed arc list and a typed demand. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphRouteSymbol := SteinerGraphSeedStartSymbol
private abbrev GraphRouteLookup := steinerUnaryGraphHopLookupMachine
private abbrev GraphRouteScores := steinerUnaryGraphArcScoresMachine
private abbrev GraphRoutePath := steinerUnaryScoredPathMachine

private instance : Fintype GraphRouteLookup.Λ := GraphRouteLookup.ΛFin
private instance : Fintype GraphRouteLookup.σ := GraphRouteLookup.σFin
private instance : Fintype GraphRouteScores.Λ := GraphRouteScores.ΛFin
private instance : Fintype GraphRouteScores.σ := GraphRouteScores.σFin
private instance : Fintype GraphRoutePath.Λ := GraphRoutePath.ΛFin
private instance : Fintype GraphRoutePath.σ := GraphRoutePath.σFin

private inductive GraphRouteKey where
  | target | source
  deriving DecidableEq

private instance : Fintype GraphRouteKey where
  elems := {.target,.source}
  complete := by intro key; cases key <;> simp

private inductive GraphRouteMove where
  | archiveGraph | feedQuery | saveDistance | feedScores | saveScores | feedRows | feedDistance | feedSource
  deriving DecidableEq

private instance : Fintype GraphRouteMove where
  elems := {.archiveGraph,.feedQuery,.saveDistance,.feedScores,.saveScores,.feedRows,.feedDistance,.feedSource}
  complete := by intro move; cases move <;> simp

private inductive GraphRouteLabel where
  | scan (key : GraphRouteKey)
  | move (part : GraphRouteMove)
  | query (label : GraphRouteLookup.Λ)
  | score (label : GraphRouteScores.Λ)
  | path (label : GraphRoutePath.Λ)
  | finish
  deriving Fintype

private inductive GraphRoutePort where
  | live | answer | path | query | scores | source | distance
  deriving DecidableEq

private def graphRouteSlot : GraphRoutePort → Fin 32
  | .live => 5
  | .answer => 3
  | .path => 0
  | .query => 28
  | .scores => 29
  | .source => 30
  | .distance => 31

private abbrev GraphRouteRegister := Option GraphRouteSymbol × GraphRouteLookup.σ × GraphRouteScores.σ × GraphRoutePath.σ
private abbrev GraphRouteCode := StackMachineTag.Program (Fin 32) GraphRouteSymbol GraphRouteLabel GraphRouteRegister

private def graphRouteInitial : GraphRouteRegister :=
  (none,GraphRouteLookup.initialState,GraphRouteScores.initialState,GraphRoutePath.initialState)
private def graphRouteTally : GraphRouteSymbol := steinerGraphSeedWordSymbol (some true)
private def graphRouteEnd : GraphRouteSymbol := steinerGraphSeedWordSymbol none
private abbrev graphRouteTallies (n : ℕ) := List.replicate n graphRouteTally
private def graphRouteField (n : ℕ) : List GraphRouteSymbol := graphRouteTallies n++[graphRouteEnd]

private def graphRouteHopSymbol (s : SteinerUnaryCappedRowsSymbol) : GraphRouteSymbol := Sum.inr (Sum.inr s)
private def graphRouteReadHop : GraphRouteSymbol → Option SteinerUnaryCappedRowsSymbol
  | Sum.inr (Sum.inr s) => some s
  | _ => none

private def graphRouteQueryTag :
    StackMachineTag SteinerUnaryCappedRowsSymbol GraphRouteSymbol GraphRouteLookup.Λ GraphRouteLabel
      GraphRouteLookup.σ GraphRouteRegister where
  writeSymbol := graphRouteHopSymbol
  readSymbol := graphRouteReadHop
  writeRegister r := (none,r,GraphRouteScores.initialState,GraphRoutePath.initialState)
  readRegister r := r.2.1
  writeLabel := .query
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphRouteScoresTag :
    StackMachineTag GraphRouteSymbol GraphRouteSymbol GraphRouteScores.Λ GraphRouteLabel
      GraphRouteScores.σ GraphRouteRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,GraphRouteLookup.initialState,r,GraphRoutePath.initialState)
  readRegister r := r.2.2.1
  writeLabel := .score
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphRoutePathTag :
    StackMachineTag GraphRouteSymbol GraphRouteSymbol GraphRoutePath.Λ GraphRouteLabel
      GraphRoutePath.σ GraphRouteRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,GraphRouteLookup.initialState,GraphRouteScores.initialState,r)
  readRegister r := r.2.2.2
  writeLabel := .path
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphRouteSlots {k : ℕ} (upper : k ≤ 32) : Fin k ↪ Fin 32 where
  toFun i := ⟨i.val,i.isLt.trans_le upper⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 32 → ℕ) same)

private def graphRouteQuerySlots : Fin 18 ↪ Fin 32 := graphRouteSlots (by decide)
private def graphRouteScoresSlots : Fin 28 ↪ Fin 32 := graphRouteSlots (by decide)
private def graphRoutePathSlots : Fin 10 ↪ Fin 32 := graphRouteSlots (by decide)

private def graphRouteQueryStart : GraphRouteLabel := .query GraphRouteLookup.main
private def graphRouteScoresStart : GraphRouteLabel := .score GraphRouteScores.main
private def graphRoutePathStart : GraphRouteLabel := .path GraphRoutePath.main

private def graphRouteNext (label : GraphRouteLabel) : GraphRouteCode :=
  load (fun _ => graphRouteInitial) (goto fun _ => label)
private def graphRouteStop : GraphRouteCode := load (fun _ => graphRouteInitial) halt
private def graphRoutePop (port : GraphRoutePort) (rest : GraphRouteCode) : GraphRouteCode :=
  pop (graphRouteSlot port)
    (fun _ symbol => (symbol,GraphRouteLookup.initialState,GraphRouteScores.initialState,GraphRoutePath.initialState)) rest
private def graphRouteKeep (ports : List GraphRoutePort) (rest : GraphRouteCode) : GraphRouteCode :=
  ports.foldr (fun port code => push (graphRouteSlot port) (fun r => r.1.getD graphRouteEnd) code) rest

private def graphRouteScanTo : GraphRouteKey → List GraphRoutePort
  | .target => [.query,.scores]
  | .source => [.query,.source]

private def graphRouteScanAfter : GraphRouteKey → GraphRouteLabel
  | .target => .scan .source
  | .source => .move .archiveGraph

private def graphRouteMoveFrom : GraphRouteMove → GraphRoutePort
  | .archiveGraph => .live
  | .feedQuery | .feedRows => .query
  | .saveDistance | .saveScores => .answer
  | .feedScores => .scores
  | .feedDistance => .distance
  | .feedSource => .source

private def graphRouteMoveTo : GraphRouteMove → List GraphRoutePort
  | .archiveGraph => [.query,.scores]
  | .feedQuery | .feedScores => [.live]
  | .saveDistance => [.distance]
  | .saveScores => [.query]
  | .feedRows | .feedDistance | .feedSource => [.path]

private def graphRouteMoveNext : GraphRouteMove → GraphRouteLabel
  | .archiveGraph => .move .feedQuery
  | .feedQuery => graphRouteQueryStart
  | .saveDistance => .move .feedScores
  | .feedScores => graphRouteScoresStart
  | .saveScores => .move .feedRows
  | .feedRows => .move .feedDistance
  | .feedDistance => .move .feedSource
  | .feedSource => graphRoutePathStart

private def graphRoutePrefix : GraphRouteMove → Option GraphRouteSymbol
  | .saveScores => some (steinerSeedIndexFieldEnd true)
  | _ => none

private def graphRouteAfterMove (part : GraphRouteMove) : GraphRouteCode :=
  let next := graphRouteNext (graphRouteMoveNext part)
  (graphRoutePrefix part).elim next (fun symbol => push (graphRouteSlot .path) (fun _ => symbol) next)

private def graphRouteQueryCode : GraphRouteLabel → StackMachineTag.Program (Fin 18)
    GraphRouteSymbol GraphRouteLabel GraphRouteRegister
  | .query label => graphRouteQueryTag.returningStatement (.move .saveDistance) (GraphRouteLookup.m label)
  | _ => halt

private def graphRouteScoresCode : GraphRouteLabel → StackMachineTag.Program (Fin 28)
    GraphRouteSymbol GraphRouteLabel GraphRouteRegister
  | .score label => graphRouteScoresTag.returningStatement (.move .saveScores) (GraphRouteScores.m label)
  | _ => halt

private def graphRoutePathCode : GraphRouteLabel → StackMachineTag.Program (Fin 10)
    GraphRouteSymbol GraphRouteLabel GraphRouteRegister
  | .path label => graphRoutePathTag.returningStatement .finish (GraphRoutePath.m label)
  | _ => halt

private def graphRouteProgram : GraphRouteLabel → GraphRouteCode
  | .scan key => graphRoutePop .live <| graphRouteKeep (graphRouteScanTo key) <|
      branch (fun r => decide (r.1 = some graphRouteEnd))
        (graphRouteNext (graphRouteScanAfter key)) (graphRouteNext (.scan key))
  | .move part => graphRoutePop (graphRouteMoveFrom part) <| branch (fun r => r.1.isSome)
      (graphRouteKeep (graphRouteMoveTo part) (graphRouteNext (.move part))) (graphRouteAfterMove part)
  | .query label => StackIndexEmbedding.statement graphRouteQuerySlots (graphRouteQueryCode (.query label))
  | .score label => StackIndexEmbedding.statement graphRouteScoresSlots (graphRouteScoresCode (.score label))
  | .path label => StackIndexEmbedding.statement graphRoutePathSlots (graphRoutePathCode (.path label))
  | .finish => graphRouteStop

/-- Compute the source distance and the destination-scored table from the
same graph, then run the ordered route reconstruction. -/
abbrev steinerUnaryGraphShortestPathMachine : FinTM2 where
  K := Fin 32
  k₀ := 5
  k₁ := 0
  Γ _ := GraphRouteSymbol
  Λ := GraphRouteLabel
  main := .scan .target
  σ := GraphRouteRegister
  initialState := graphRouteInitial
  m := graphRouteProgram

/-- The target and source keys precede the original graph header and arc list. -/
def encodeSteinerUnaryGraphShortestPath {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    List GraphRouteSymbol :=
  (encodeSteinerUnaryGraphHopLookup rows source target).map graphRouteHopSymbol

/-- Preserve the first shortest arc in the original order at every hop. -/
def steinerUnaryGraphShortestPathAnswer {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    List GraphRouteSymbol :=
  encodeSteinerUnaryScoredPathAnswer
    ((steinerShortestPathFromHopColumn rows (fun v => hops rows.toFinset v target) source target).map
      (List.map steinerUnaryArcValues))

/-- The raw-graph answer describes a simple shortest walk exactly when
the directed demand is reachable. -/
theorem steinerUnaryGraphShortestPathAnswer_spec {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    let answer := steinerUnaryGraphShortestPathAnswer rows source target
    (answer = [] ∧ ¬ Reach rows.toFinset source target) ∨
      ∃ path, answer = encodeSteinerUnaryScoredPathAnswer (some (path.map steinerUnaryArcValues)) ∧
        SimpleWalk rows.toFinset source target path ∧ path.length = hops rows.toFinset source target ∧
          ∀ earlier < path.length, source ∉ reachIn rows.toFinset target earlier := by
  rcases steinerShortestPathFromHopColumn_spec rows (fun v => hops rows.toFinset v target) source target (fun _ => rfl) with
    ⟨missing,unreachable⟩ | ⟨path,found,walk,length,minimal⟩
  · exact Or.inl ⟨by simp only [steinerUnaryGraphShortestPathAnswer,missing,Option.map_none,encodeSteinerUnaryScoredPathAnswer],
      unreachable⟩
  · exact Or.inr ⟨path,by simp only [steinerUnaryGraphShortestPathAnswer,found,Option.map_some],walk,length,minimal⟩

@[ext]
private structure GraphRouteWords where
  live : List GraphRouteSymbol := []
  answer : List GraphRouteSymbol := []
  path : List GraphRouteSymbol := []
  query : List GraphRouteSymbol := []
  scores : List GraphRouteSymbol := []
  source : List GraphRouteSymbol := []
  distance : List GraphRouteSymbol := []

private def graphRouteGet (words : GraphRouteWords) : GraphRoutePort → List GraphRouteSymbol
  | .live => words.live
  | .answer => words.answer
  | .path => words.path
  | .query => words.query
  | .scores => words.scores
  | .source => words.source
  | .distance => words.distance

private def graphRoutePut (words : GraphRouteWords) (port : GraphRoutePort) (data : List GraphRouteSymbol) :
    GraphRouteWords :=
  match port with
  | .live => {words with live := data}
  | .answer => {words with answer := data}
  | .path => {words with path := data}
  | .query => {words with query := data}
  | .scores => {words with scores := data}
  | .source => {words with source := data}
  | .distance => {words with distance := data}

private def graphRouteTapes (words : GraphRouteWords) (i : Fin 32) : List GraphRouteSymbol :=
  if i = 5 then words.live else if i = 3 then words.answer else if i = 0 then words.path
  else if i = 28 then words.query else if i = 29 then words.scores else if i = 30 then words.source
  else if i = 31 then words.distance else []

private def graphRouteCfg (label : Option GraphRouteLabel) (words : GraphRouteWords) :
    steinerUnaryGraphShortestPathMachine.Cfg :=
  ⟨label,graphRouteInitial,graphRouteTapes words⟩

private abbrev GraphRouteRun (a b : steinerUnaryGraphShortestPathMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryGraphShortestPathMachine.step a (some b) time

private def graphRouteOne {a b : steinerUnaryGraphShortestPathMachine.Cfg}
    (move : steinerUnaryGraphShortestPathMachine.step a = some b) : GraphRouteRun a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩

private def graphRouteThen {a b c : steinerUnaryGraphShortestPathMachine.Cfg} {x y : ℕ}
    (first : GraphRouteRun a b x) (second : GraphRouteRun b c y) : GraphRouteRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def graphRouteWithin {a b : steinerUnaryGraphShortestPathMachine.Cfg} {x y : ℕ}
    (run : GraphRouteRun a b x) (fits : x ≤ y) : GraphRouteRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem graphRouteRead (words : GraphRouteWords) (port : GraphRoutePort) :
    graphRouteTapes words (graphRouteSlot port) = graphRouteGet words port := by
  cases port <;> rfl

private theorem graphRouteWrite (words : GraphRouteWords) (port : GraphRoutePort) (data : List GraphRouteSymbol) :
    Function.update (graphRouteTapes words) (graphRouteSlot port) data =
      graphRouteTapes (graphRoutePut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem graphRouteGetPut (words : GraphRouteWords) (port read : GraphRoutePort) (data : List GraphRouteSymbol) :
    graphRouteGet (graphRoutePut words port data) read = if read = port then data else graphRouteGet words read := by
  cases port <;> cases read <;> rfl

private theorem graphRoutePutPut (words : GraphRouteWords) (port : GraphRoutePort)
    (first second : List GraphRouteSymbol) :
    graphRoutePut (graphRoutePut words port first) port second = graphRoutePut words port second := by
  cases port <;> rfl

private theorem graphRouteWordsEq {a b : GraphRouteWords} (equal : ∀ port, graphRouteGet a port = graphRouteGet b port) :
    a = b :=
  GraphRouteWords.ext (equal .live) (equal .answer) (equal .path) (equal .query)
    (equal .scores) (equal .source) (equal .distance)

private def graphRoutePrepend (ports : List GraphRoutePort) (data : List GraphRouteSymbol)
    (words : GraphRouteWords) : GraphRouteWords :=
  ports.foldl (fun ws port => graphRoutePut ws port (data++graphRouteGet ws port)) words

private theorem graphRoutePrependRead (ports : List GraphRoutePort) (unique : ports.Nodup)
    (data : List GraphRouteSymbol) (words : GraphRouteWords) (port : GraphRoutePort) :
    graphRouteGet (graphRoutePrepend ports data words) port =
      if port ∈ ports then data++graphRouteGet words port else graphRouteGet words port := by
  induction ports generalizing words with
  | nil => simp [graphRoutePrepend]
  | cons first rest ih =>
    let next := graphRoutePut words first (data++graphRouteGet words first)
    have separate := List.nodup_cons.mp unique
    change graphRouteGet (graphRoutePrepend rest data next) port =
      if port ∈ first::rest then data++graphRouteGet words port else graphRouteGet words port
    rw [ih separate.2,graphRouteGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem graphRoutePrependEmpty (ports : List GraphRoutePort) (unique : ports.Nodup) (words : GraphRouteWords) :
    graphRoutePrepend ports [] words = words := by
  apply graphRouteWordsEq
  intro port
  simp only [graphRoutePrependRead ports unique,List.nil_append,ite_self]

private theorem graphRoutePrependAppend (ports : List GraphRoutePort) (unique : ports.Nodup)
    (first second : List GraphRouteSymbol) (words : GraphRouteWords) :
    graphRoutePrepend ports first (graphRoutePrepend ports second words) = graphRoutePrepend ports (first++second) words := by
  apply graphRouteWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [graphRoutePrependRead ports unique,present,List.append_assoc]

private theorem graphRoutePrependWrite (ports : List GraphRoutePort) (unique : ports.Nodup)
    (part : GraphRoutePort) (apart : part ∉ ports) (prefixWord data : List GraphRouteSymbol) (words : GraphRouteWords) :
    graphRoutePrepend ports prefixWord (graphRoutePut words part data) =
      graphRoutePut (graphRoutePrepend ports prefixWord words) part data := by
  apply graphRouteWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [graphRoutePrependRead ports unique,graphRouteGetPut,apart]
  · simp [graphRoutePrependRead ports unique,graphRouteGetPut,same]

private theorem graphRouteKeepStepAux (ports : List GraphRoutePort) (symbol : GraphRouteSymbol)
    (rest : GraphRouteCode) (words : GraphRouteWords) :
    TM2.stepAux (graphRouteKeep ports rest)
        (some symbol,GraphRouteLookup.initialState,GraphRouteScores.initialState,GraphRoutePath.initialState)
        (graphRouteTapes words) =
      TM2.stepAux rest
        (some symbol,GraphRouteLookup.initialState,GraphRouteScores.initialState,GraphRoutePath.initialState)
        (graphRouteTapes (graphRoutePrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (graphRouteKeep ports rest) _ (Function.update (graphRouteTapes words) (graphRouteSlot port)
        (symbol::graphRouteTapes words (graphRouteSlot port))) = _
    rw [graphRouteRead,graphRouteWrite]
    exact ih _

private theorem graphRouteMoveUnique (part : GraphRouteMove) : (graphRouteMoveTo part).Nodup := by
  cases part <;> decide

private theorem graphRouteMoveApart (part : GraphRouteMove) : graphRouteMoveFrom part ∉ graphRouteMoveTo part := by
  cases part <;> decide

private def graphRouteAfterWords (part : GraphRouteMove) (words : GraphRouteWords) : GraphRouteWords :=
  (graphRoutePrefix part).elim words (fun symbol => {words with path := symbol::words.path})

private theorem graphRouteMoveOne (part : GraphRouteMove) (symbol : GraphRouteSymbol) (tail : List GraphRouteSymbol)
    (words : GraphRouteWords) :
    steinerUnaryGraphShortestPathMachine.step
      (graphRouteCfg (some (.move part)) (graphRoutePut words (graphRouteMoveFrom part) (symbol::tail))) =
      some (graphRouteCfg (some (.move part))
        (graphRoutePut (graphRoutePrepend (graphRouteMoveTo part) [symbol] words) (graphRouteMoveFrom part) tail)) := by
  change some (TM2.stepAux (graphRouteProgram (.move part)) graphRouteInitial
    (graphRouteTapes (graphRoutePut words (graphRouteMoveFrom part) (symbol::tail)))) = _
  simp only [graphRouteProgram,graphRoutePop,TM2.stepAux,graphRouteRead,graphRouteGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,graphRouteWrite,graphRoutePutPut]
  rw [graphRouteKeepStepAux,graphRoutePrependWrite _ (graphRouteMoveUnique part) _ (graphRouteMoveApart part)]
  rfl

private theorem graphRouteMoveLast (part : GraphRouteMove) (words : GraphRouteWords) :
    steinerUnaryGraphShortestPathMachine.step
      (graphRouteCfg (some (.move part)) (graphRoutePut words (graphRouteMoveFrom part) [])) =
      some (graphRouteCfg (some (graphRouteMoveNext part))
        (graphRouteAfterWords part (graphRoutePut words (graphRouteMoveFrom part) []))) := by
  change some (TM2.stepAux (graphRouteProgram (.move part)) graphRouteInitial
    (graphRouteTapes (graphRoutePut words (graphRouteMoveFrom part) []))) = _
  simp only [graphRouteProgram,graphRoutePop,TM2.stepAux,graphRouteRead,graphRouteGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,graphRouteWrite,graphRoutePutPut]
  unfold graphRouteAfterMove graphRouteAfterWords
  cases output : graphRoutePrefix part with
  | none => rfl
  | some symbol =>
    change some (TM2.stepAux (graphRouteNext (graphRouteMoveNext part)) graphRouteInitial (Function.update _ _ _)) = _
    rw [graphRouteWrite]
    rfl

private def graphRouteMove (part : GraphRouteMove) (data : List GraphRouteSymbol) (words : GraphRouteWords) :
    GraphRouteRun (graphRouteCfg (some (.move part)) (graphRoutePut words (graphRouteMoveFrom part) data))
      (graphRouteCfg (some (graphRouteMoveNext part)) (graphRouteAfterWords part (graphRoutePut
        (graphRoutePrepend (graphRouteMoveTo part) data.reverse words) (graphRouteMoveFrom part) []))) (data.length+1) := by
  induction data generalizing words with
  | nil =>
    rw [List.reverse_nil,graphRoutePrependEmpty _ (graphRouteMoveUnique part)]
    exact graphRouteOne (graphRouteMoveLast part words)
  | cons symbol data ih =>
    have first := graphRouteOne (graphRouteMoveOne part symbol data words)
    have all := graphRouteThen first (ih (graphRoutePrepend (graphRouteMoveTo part) [symbol] words))
    rw [graphRoutePrependAppend _ (graphRouteMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem graphRouteScanUnique (key : GraphRouteKey) : (graphRouteScanTo key).Nodup := by
  cases key <;> decide

private theorem graphRouteScanApart (key : GraphRouteKey) : GraphRoutePort.live ∉ graphRouteScanTo key := by
  cases key <;> decide

private theorem graphRouteScanOne (key : GraphRouteKey) (last : Bool)
    (word : List GraphRouteSymbol) (words : GraphRouteWords) :
    let symbol := if last then graphRouteEnd else graphRouteTally
    steinerUnaryGraphShortestPathMachine.step (graphRouteCfg (some (.scan key)) {words with live := symbol::word}) =
      some (graphRouteCfg (some (if last then graphRouteScanAfter key else .scan key))
        {graphRoutePrepend (graphRouteScanTo key) [symbol] words with live := word}) := by
  let symbol := if last then graphRouteEnd else graphRouteTally
  change some (TM2.stepAux (graphRouteProgram (.scan key)) graphRouteInitial
    (graphRouteTapes (graphRoutePut words .live (symbol::word)))) = _
  simp only [graphRouteProgram,graphRoutePop,TM2.stepAux,graphRouteRead,graphRouteGetPut,ite_true,
    List.head?_cons,List.tail_cons,graphRouteWrite,graphRoutePutPut]
  rw [graphRouteKeepStepAux,graphRoutePrependWrite _ (graphRouteScanUnique key) _ (graphRouteScanApart key)]
  cases last <;> rfl

private theorem graphRouteFieldSucc (value : ℕ) : graphRouteField (value+1) = graphRouteTally::graphRouteField value := by
  simp only [graphRouteField,graphRouteTallies,List.replicate_succ,List.cons_append]

private theorem graphRouteFieldLength (value : ℕ) : (graphRouteField value).length = value+1 := by
  simp only [graphRouteField,graphRouteTallies,List.length_append,List.length_replicate,List.length_singleton]

private def graphRouteScan (key : GraphRouteKey) (value : ℕ) (word : List GraphRouteSymbol) (words : GraphRouteWords) :
    GraphRouteRun (graphRouteCfg (some (.scan key)) {words with live := graphRouteField value++word})
      (graphRouteCfg (some (graphRouteScanAfter key))
        {graphRoutePrepend (graphRouteScanTo key) (graphRouteField value).reverse words with live := word})
      (value+1) := by
  induction value generalizing words with
  | zero => exact graphRouteOne (graphRouteScanOne key true word words)
  | succ value ih =>
    have first := graphRouteOne (graphRouteScanOne key false (graphRouteField value++word) words)
    have rest := ih (graphRoutePrepend (graphRouteScanTo key) [graphRouteTally] words)
    have all := graphRouteThen first rest
    rw [graphRoutePrependAppend _ (graphRouteScanUnique key)] at all
    simpa only [graphRouteFieldSucc,List.cons_append,List.reverse_cons,Nat.add_comm,Bool.false_eq_true,ite_false] using all

private theorem graphRouteInit (word : List GraphRouteSymbol) :
    initList steinerUnaryGraphShortestPathMachine word = graphRouteCfg (some (.scan .target)) {live := word} := by
  apply congrArg (fun stk : Fin 32 → List GraphRouteSymbol =>
    (⟨some (.scan .target),graphRouteInitial,stk⟩ : steinerUnaryGraphShortestPathMachine.Cfg))
  funext i
  simp [steinerUnaryGraphShortestPathMachine,graphRouteTapes]

private theorem graphRouteHalt (word : List GraphRouteSymbol) :
    haltList steinerUnaryGraphShortestPathMachine word = graphRouteCfg none {path := word} := by
  apply congrArg (fun stk : Fin 32 → List GraphRouteSymbol =>
    (⟨none,graphRouteInitial,stk⟩ : steinerUnaryGraphShortestPathMachine.Cfg))
  funext i
  by_cases output : i = 0
  · subst i; rfl
  · simp [steinerUnaryGraphShortestPathMachine,graphRouteTapes,output]

private def graphRoutePassive (words : GraphRouteWords) : GraphRouteWords :=
  {words with live := [],answer := [],path := []}

private theorem graphRoutePassiveBelow (words : GraphRouteWords) (i : Fin 32) (lower : i.val < 28) :
    graphRouteTapes (graphRoutePassive words) i = [] := by
  have apart (j : Fin 32) (high : 28 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp only [graphRouteTapes,graphRoutePassive,apart 28 (by decide),apart 29 (by decide),apart 30 (by decide),
    apart 31 (by decide),ite_false,ite_self]

private noncomputable def graphRouteMounted {k : ℕ} {A L R : Type}
    (slot : Fin k ↪ Fin 32) (tag : StackMachineTag A GraphRouteSymbol L GraphRouteLabel R GraphRouteRegister)
    (returnTo : GraphRouteLabel) (words : GraphRouteWords) (c : Turing.TM2.Cfg (fun _ : Fin k => A) L R) :
    steinerUnaryGraphShortestPathMachine.Cfg :=
  StackIndexEmbedding.configuration slot (graphRouteTapes (graphRoutePassive words))
    (tag.returningConfiguration returnTo c)

private noncomputable def graphRouteMountRun {k : ℕ} {A L R : Type}
    (slot : Fin k ↪ Fin 32) (tag : StackMachineTag A GraphRouteSymbol L GraphRouteLabel R GraphRouteRegister)
    (returnTo : GraphRouteLabel) (words : GraphRouteWords)
    (base : L → StackMachineTag.Program (Fin k) A L R)
    (code : GraphRouteLabel → StackMachineTag.Program (Fin k) GraphRouteSymbol GraphRouteLabel GraphRouteRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, graphRouteProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => A) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    GraphRouteRun (graphRouteMounted slot tag returnTo words a) (graphRouteMounted slot tag returnTo words b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => A) L R} (step : TM2.step base c = some d) :
      steinerUnaryGraphShortestPathMachine.step (graphRouteMounted slot tag returnTo words c) =
        some (graphRouteMounted slot tag returnTo words d) := by
    have ret := tag.step_embedded_return returnTo tagged step
    have lift := StackIndexEmbedding.step_on slot (base := code) (graphRouteTapes (graphRoutePassive words))
      (tag.returningConfiguration returnTo c)
    rw [ret] at lift
    rcases c with ⟨label,r,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lift
      rw [← mounted l] at lift
      exact lift
  have trace := iterate_map_some (graphRouteMounted slot tag returnTo words) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem graphRouteMountedTapes {k : ℕ} (slot : Fin k ↪ Fin 32)
    (below : ∀ i, (slot i).val < 28) (port : GraphRoutePort) (atPort : Fin k) (portEq : slot atPort = graphRouteSlot port)
    (word : List GraphRouteSymbol) (words : GraphRouteWords) (active : Fin k → List GraphRouteSymbol)
    (shape : ∀ i, active i = if i = atPort then word else []) :
    StackIndexEmbedding.tapesAt slot active (graphRouteTapes (graphRoutePassive words)) =
      graphRouteTapes (graphRoutePut (graphRoutePassive words) port word) := by
  rw [← graphRouteWrite,← portEq]
  funext i
  by_cases used : ∃ j, slot j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = atPort
    · subst j; simp
    · rw [Function.update_of_ne (slot.injective.ne equal),ite_eq_right equal,graphRoutePassiveBelow _ _ (below j)]
  · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside atPort).symm]

private theorem graphRouteBoundary {k : ℕ} {A L R : Type}
    (slot : Fin k ↪ Fin 32) (below : ∀ i, (slot i).val < 28)
    (tag : StackMachineTag A GraphRouteSymbol L GraphRouteLabel R GraphRouteRegister)
    (returnTo label : GraphRouteLabel) (words : GraphRouteWords) (port : GraphRoutePort) (atPort : Fin k)
    (portEq : slot atPort = graphRouteSlot port) (word : List GraphRouteSymbol)
    (c : Turing.TM2.Cfg (fun _ : Fin k => A) L R)
    (labelEq : (tag.returningConfiguration returnTo c).l = some label)
    (registerEq : tag.writeRegister c.var = graphRouteInitial)
    (tapesEq : ∀ i, (c.stk i).map tag.writeSymbol = if i = atPort then word else []) :
    graphRouteMounted slot tag returnTo words c = graphRouteCfg (some label)
      (graphRoutePut (graphRoutePassive words) port word) := by
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (graphRouteTapes (graphRoutePassive words))⟩ :
    steinerUnaryGraphShortestPathMachine.Cfg) = _
  rw [labelEq,registerEq,graphRouteMountedTapes slot below port atPort portEq word words _ tapesEq]
  rfl

private noncomputable def graphRouteQueryRun (words : GraphRouteWords)
    {input output : List SteinerUnaryCappedRowsSymbol} {time : ℕ}
    (run : TM2OutputsInTime GraphRouteLookup input (some output) time) :
    GraphRouteRun (graphRouteCfg (some graphRouteQueryStart) {graphRoutePassive words with live := input.map graphRouteHopSymbol})
      (graphRouteCfg (some (.move .saveDistance)) {graphRoutePassive words with answer := output.map graphRouteHopSymbol}) time := by
  let returnTo : GraphRouteLabel := .move .saveDistance
  have below (i : Fin 18) : (graphRouteQuerySlots i).val < 28 := i.isLt.trans_le (by decide)
  have ready := graphRouteBoundary graphRouteQuerySlots below graphRouteQueryTag returnTo graphRouteQueryStart words
    .live 5 rfl (input.map graphRouteHopSymbol) (initList GraphRouteLookup input) rfl rfl (by
      intro i
      by_cases same : i = 5
      · subst i; rfl
      · simp [initList,GraphRouteLookup,same])
  have done := graphRouteBoundary graphRouteQuerySlots below graphRouteQueryTag returnTo returnTo words
    .answer 3 rfl (output.map graphRouteHopSymbol) (haltList GraphRouteLookup output) rfl rfl (by
      intro i
      by_cases same : i = 3
      · subst i; rfl
      · simp [haltList,GraphRouteLookup,same])
  have lifted := graphRouteMountRun graphRouteQuerySlots graphRouteQueryTag returnTo words GraphRouteLookup.m
    graphRouteQueryCode (fun _ => rfl) (fun _ => rfl) run
  rw [ready,done] at lifted
  exact lifted

private noncomputable def graphRouteScoresRun (words : GraphRouteWords)
    {input output : List GraphRouteSymbol} {time : ℕ}
    (run : TM2OutputsInTime GraphRouteScores input (some output) time) :
    GraphRouteRun (graphRouteCfg (some graphRouteScoresStart) {graphRoutePassive words with live := input})
      (graphRouteCfg (some (.move .saveScores)) {graphRoutePassive words with answer := output}) time := by
  let returnTo : GraphRouteLabel := .move .saveScores
  have below (i : Fin 28) : (graphRouteScoresSlots i).val < 28 := i.isLt
  have ready := graphRouteBoundary graphRouteScoresSlots below graphRouteScoresTag returnTo graphRouteScoresStart words
    .live 5 rfl input (initList GraphRouteScores input) rfl rfl (by
      intro i
      change ((initList GraphRouteScores input).stk i).map id = _
      rw [List.map_id]
      rfl)
  have done := graphRouteBoundary graphRouteScoresSlots below graphRouteScoresTag returnTo returnTo words
    .answer 3 rfl output (haltList GraphRouteScores output) rfl rfl (by
      intro i
      change ((haltList GraphRouteScores output).stk i).map id = _
      rw [List.map_id]
      rfl)
  have lifted := graphRouteMountRun graphRouteScoresSlots graphRouteScoresTag returnTo words GraphRouteScores.m
    graphRouteScoresCode (fun _ => rfl) (fun _ => rfl) run
  rw [ready,done] at lifted
  exact lifted

private noncomputable def graphRoutePathRun {input output : List GraphRouteSymbol} {time : ℕ}
    (run : TM2OutputsInTime GraphRoutePath input (some output) time) :
    GraphRouteRun (graphRouteCfg (some graphRoutePathStart) {path := input})
      (haltList steinerUnaryGraphShortestPathMachine output) (time+1) := by
  have below (i : Fin 10) : (graphRoutePathSlots i).val < 28 := i.isLt.trans_le (by decide)
  have ready := graphRouteBoundary graphRoutePathSlots below graphRoutePathTag .finish graphRoutePathStart {}
    .path 0 rfl input (initList GraphRoutePath input) rfl rfl (by
      intro i
      change ((initList GraphRoutePath input).stk i).map id = _
      rw [List.map_id]
      rfl)
  have done := graphRouteBoundary graphRoutePathSlots below graphRoutePathTag .finish .finish {}
    .path 0 rfl output (haltList GraphRoutePath output) rfl rfl (by
      intro i
      change ((haltList GraphRoutePath output).stk i).map id = _
      rw [List.map_id]
      rfl)
  have lifted := graphRouteMountRun graphRoutePathSlots graphRoutePathTag .finish {} GraphRoutePath.m
    graphRoutePathCode (fun _ => rfl) (fun _ => rfl) run
  rw [ready,done] at lifted
  rw [graphRouteHalt]
  exact graphRouteThen lifted (graphRouteOne rfl)

private theorem graphRouteFields (a b : ℕ) :
    (encodeSteinerUnaryRoundPriorVector [a,b]).map graphRouteHopSymbol = graphRouteField a++graphRouteField b := by
  simp only [encodeSteinerUnaryRoundPriorVector,graphRouteField,graphRouteTallies,graphRouteEnd,graphRouteTally,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.map_replicate,List.map_singleton]
  rfl

private def graphRouteGraph {n : ℕ} (rows : List (Fin n × Fin n)) : List GraphRouteSymbol :=
  (encodeSteinerUnaryGraphHopCodes rows).map graphRouteHopSymbol

private theorem graphRouteInput_split {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    encodeSteinerUnaryGraphShortestPath rows source target =
      graphRouteField target.val++graphRouteField source.val++graphRouteGraph rows := by
  simp only [encodeSteinerUnaryGraphShortestPath,encodeSteinerUnaryGraphHopLookup,List.map_append,graphRouteFields,graphRouteGraph]

private theorem graphRouteScores_split {n : ℕ} (rows : List (Fin n × Fin n)) (target : Fin n) :
    encodeSteinerUnaryGraphArcScores rows target = graphRouteField target.val++graphRouteGraph rows := rfl

private theorem graphRouteDistance_eq (distance : ℕ) :
    (encodeSteinerUnaryHopLookupResult (some distance)).map graphRouteHopSymbol = graphRouteField distance := by
  simp only [encodeSteinerUnaryHopLookupResult,graphRouteField,List.map_append,List.map_replicate,List.map_singleton]
  rfl

private theorem graphRoutePrepared_split {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    encodeSteinerUnaryScoredPathInput (steinerUnaryDecreasingArcRows rows.toFinset rows target) source.val
      (hops rows.toFinset source target) =
    graphRouteField source.val++graphRouteField (hops rows.toFinset source target)++
      steinerUnaryGraphArcScoresAnswer rows target++[steinerSeedIndexFieldEnd true] := by
  rw [encodeSteinerUnaryScoredPathInput_eq]
  change (encodeSteinerUnaryRoundPriorVector [source.val,hops rows.toFinset source target]).map graphRouteHopSymbol++
    steinerUnaryGraphArcScoresAnswer rows target++[steinerSeedIndexFieldEnd true] = _
  rw [graphRouteFields]

private def graphRouteStart {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    let input := encodeSteinerUnaryGraphShortestPath rows source target
    let scoreFrame := encodeSteinerUnaryGraphArcScores rows target
    GraphRouteRun (initList steinerUnaryGraphShortestPathMachine input)
      (graphRouteCfg (some graphRouteQueryStart)
        {live := input,scores := scoreFrame.reverse,source := (graphRouteField source.val).reverse}) (2*input.length+2) := by
  let T := graphRouteField target.val
  let S := graphRouteField source.val
  let G := graphRouteGraph rows
  let Q := T++(S++G)
  let A := T++G
  have targetStep := graphRouteScan .target target.val (S++G) {}
  have sourceStep := graphRouteScan .source source.val G {query := T.reverse,scores := T.reverse}
  have archive := graphRouteMove .archiveGraph G {query := S.reverse++T.reverse,scores := T.reverse,source := S.reverse}
  have feed := graphRouteMove .feedQuery (G.reverse++(S.reverse++T.reverse)) {scores := A.reverse,source := S.reverse}
  simp only [graphRouteScanTo,graphRouteScanAfter,graphRouteMoveFrom,graphRouteMoveTo,graphRouteMoveNext,
    graphRouteAfterWords,graphRoutePrefix,Option.elim_none,graphRoutePut,graphRouteGet,graphRoutePrepend,List.foldl_cons,
    List.foldl_nil,List.append_nil,A,List.reverse_append,List.reverse_reverse,List.append_assoc] at targetStep sourceStep archive feed
  have all := graphRouteThen (graphRouteThen (graphRouteThen targetStep sourceStep) archive) feed
  change GraphRouteRun (initList steinerUnaryGraphShortestPathMachine (encodeSteinerUnaryGraphShortestPath rows source target))
    (graphRouteCfg (some graphRouteQueryStart) {
      live := encodeSteinerUnaryGraphShortestPath rows source target
      scores := (encodeSteinerUnaryGraphArcScores rows target).reverse
      source := S.reverse }) _
  rw [graphRouteInit,graphRouteInput_split,graphRouteScores_split]
  simp only [List.append_assoc,List.reverse_append]
  apply graphRouteWithin all
  change target.val+1+(source.val+1)+(G.length+1)+((G.reverse++(S.reverse++T.reverse)).length+1) ≤ 2*Q.length+2
  simp only [Q,T,S,List.length_append,List.length_reverse,graphRouteFieldLength]
  omega

private def graphRouteFeedScores (distance scoreFrame source : List GraphRouteSymbol) :
    GraphRouteRun (graphRouteCfg (some (.move .saveDistance))
      {answer := distance,scores := scoreFrame.reverse,source := source.reverse})
      (graphRouteCfg (some graphRouteScoresStart) {live := scoreFrame,source := source.reverse,distance := distance.reverse})
      (distance.length+scoreFrame.length+2) := by
  have save := graphRouteMove .saveDistance distance {scores := scoreFrame.reverse,source := source.reverse}
  have feed := graphRouteMove .feedScores scoreFrame.reverse {source := source.reverse,distance := distance.reverse}
  simp only [graphRouteMoveFrom,graphRouteMoveTo,graphRouteMoveNext,graphRouteAfterWords,graphRoutePrefix,
    Option.elim_none,graphRoutePut,graphRouteGet,graphRoutePrepend,List.foldl_cons,List.foldl_nil,List.append_nil,
    List.reverse_reverse,List.length_reverse] at save feed
  apply graphRouteWithin (graphRouteThen save feed)
  omega

private def graphRouteFeedPath (scores distance source : List GraphRouteSymbol) :
    GraphRouteRun (graphRouteCfg (some (.move .saveScores))
      {answer := scores,source := source.reverse,distance := distance.reverse})
      (graphRouteCfg (some graphRoutePathStart)
        {path := source++distance++scores++[steinerSeedIndexFieldEnd true]})
      (2*scores.length+distance.length+source.length+4) := by
  let marker := steinerSeedIndexFieldEnd true
  have save := graphRouteMove .saveScores scores {source := source.reverse,distance := distance.reverse}
  have table := graphRouteMove .feedRows scores.reverse
    {path := [marker],source := source.reverse,distance := distance.reverse}
  have fuel := graphRouteMove .feedDistance distance.reverse {path := scores++[marker],source := source.reverse}
  have first := graphRouteMove .feedSource source.reverse {path := distance++(scores++[marker])}
  simp only [graphRouteMoveFrom,graphRouteMoveTo,graphRouteMoveNext,graphRouteAfterWords,graphRoutePrefix,
    Option.elim_none,Option.elim_some,graphRoutePut,graphRouteGet,graphRoutePrepend,List.foldl_cons,List.foldl_nil,
    List.append_nil,List.reverse_reverse,List.length_reverse] at save table fuel first
  simp only [List.append_assoc]
  apply graphRouteWithin (graphRouteThen (graphRouteThen (graphRouteThen save table) fuel) first)
  omega

private theorem graphRouteScoresTime_eval (size : ℕ) :
    steinerUnaryGraphArcScoresMachine_polytime.time.eval size = steinerUnaryGraphArcScoresTime size := by
  simp only [steinerUnaryGraphArcScoresMachine_polytime,steinerUnaryGraphArcScoreMachine_polytime,
    steinerUnaryGraphArcScoresTime,steinerUnaryGraphArcScoreTime,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryGraphHopLookupPolynomial_eval]

private theorem graphRouteEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private def graphRouteHopPush : ℕ := steinerFinTM2PushBound GraphRouteLookup
private def graphRouteScorePush : ℕ := steinerFinTM2PushBound GraphRouteScores

/-- Charge the actual sizes of both native intermediate outputs and the
saved source field before starting path reconstruction. -/
def steinerUnaryGraphShortestPathFrameBound (size : ℕ) : ℕ :=
  3*size+graphRouteHopPush*steinerUnaryGraphHopLookupTime size+
    graphRouteScorePush*steinerUnaryGraphArcScoresTime size+1

/-- A polynomial transition bound in the original graph-and-demand length. -/
def steinerUnaryGraphShortestPathTime (size : ℕ) : ℕ :=
  let frame := steinerUnaryGraphShortestPathFrameBound size
  steinerUnaryGraphHopLookupTime size+steinerUnaryGraphArcScoresTime size+
    steinerUnaryScoredPathTime frame+3*size+2*frame+11

/-- The original graph and typed demand compute one exact encoded shortest
path, including a marker-only diagonal and the empty unreachable answer. -/
noncomputable def steinerUnaryGraphShortestPathMachine_run {n : ℕ} (rows : List (Fin n × Fin n))
    (source target : Fin n) :
    let input := encodeSteinerUnaryGraphShortestPath rows source target
    TM2OutputsInTime steinerUnaryGraphShortestPathMachine input (some (steinerUnaryGraphShortestPathAnswer rows source target))
      (steinerUnaryGraphShortestPathTime input.length) := by
  let input := encodeSteinerUnaryGraphShortestPath rows source target
  let scoreFrame := encodeSteinerUnaryGraphArcScores rows target
  let sourceField := graphRouteField source.val
  let distance := hops rows.toFinset source target
  let distanceField := graphRouteField distance
  let scores := steinerUnaryGraphArcScoresAnswer rows target
  let prepared := encodeSteinerUnaryScoredPathInput (steinerUnaryDecreasingArcRows rows.toFinset rows target) source.val distance
  let X := input.length
  let F := steinerUnaryGraphShortestPathFrameBound X
  let H := steinerUnaryGraphHopLookupTime X
  let A := steinerUnaryGraphArcScoresTime X
  have initial := graphRouteStart rows source target
  have lookup := steinerUnaryGraphHopLookupMachine_run rows source target
  have query := graphRouteQueryRun {scores := scoreFrame.reverse,source := sourceField.reverse} lookup
  change GraphRouteRun (graphRouteCfg (some graphRouteQueryStart)
      {live := input,scores := scoreFrame.reverse,source := sourceField.reverse})
    (graphRouteCfg (some (.move .saveDistance)) {
      answer := (encodeSteinerUnaryHopLookupResult (some distance)).map graphRouteHopSymbol
      scores := scoreFrame.reverse
      source := sourceField.reverse })
    (steinerUnaryGraphHopLookupTime (encodeSteinerUnaryGraphHopLookup rows source target).length) at query
  rw [graphRouteDistance_eq] at query
  have queryLength : (encodeSteinerUnaryGraphHopLookup rows source target).length = X := by
    simp only [X,input,encodeSteinerUnaryGraphShortestPath,List.length_map]
  rw [queryLength] at query
  have feed := graphRouteFeedScores distanceField scoreFrame sourceField
  have build := steinerUnaryGraphArcScoresMachine_run rows target
  have records := graphRouteScoresRun {source := sourceField.reverse,distance := distanceField.reverse} build
  have assemble := graphRouteFeedPath scores distanceField sourceField
  have preparedShape : prepared = sourceField++distanceField++scores++[steinerSeedIndexFieldEnd true] :=
    graphRoutePrepared_split rows source target
  rw [← preparedShape] at assemble
  have route := graphRoutePathRun (steinerUnaryScoredPathMachine_graph rows source target)
  have all := graphRouteThen (graphRouteThen (graphRouteThen (graphRouteThen (graphRouteThen initial query) feed) records) assemble) route
  have inputLength : X = (graphRouteField target.val).length+sourceField.length+(graphRouteGraph rows).length := by
    simp only [X,input,graphRouteInput_split,List.length_append,sourceField]
  have scoreLength : scoreFrame.length = (graphRouteField target.val).length+(graphRouteGraph rows).length := by
    simp only [scoreFrame,graphRouteScores_split,List.length_append]
  have scoreFrameFits : scoreFrame.length ≤ X := by omega
  have sourceFits : sourceField.length ≤ X := by omega
  have scoreTimeFits : steinerUnaryGraphArcScoresTime scoreFrame.length ≤ A := by
    change steinerUnaryGraphArcScoresTime scoreFrame.length ≤ steinerUnaryGraphArcScoresTime X
    rw [← graphRouteScoresTime_eval,← graphRouteScoresTime_eval]
    exact graphRouteEvalMono _ scoreFrameFits
  have distanceFits := steinerFinTM2OutputLength_le GraphRouteLookup lookup
  change (encodeSteinerUnaryHopLookupResult (some distance)).length ≤
    (encodeSteinerUnaryGraphHopLookup rows source target).length+
      graphRouteHopPush*steinerUnaryGraphHopLookupTime (encodeSteinerUnaryGraphHopLookup rows source target).length at distanceFits
  have distanceLength : distanceField.length = (encodeSteinerUnaryHopLookupResult (some distance)).length := by
    change (graphRouteField distance).length = _
    rw [← graphRouteDistance_eq distance,List.length_map]
  rw [queryLength,← distanceLength] at distanceFits
  have scoresFit := steinerFinTM2OutputLength_le GraphRouteScores build
  change scores.length ≤ scoreFrame.length+graphRouteScorePush*steinerUnaryGraphArcScoresTime scoreFrame.length at scoresFit
  have recordsFit : scores.length ≤ X+graphRouteScorePush*A :=
    scoresFit.trans (Nat.add_le_add scoreFrameFits (Nat.mul_le_mul_left _ scoreTimeFits))
  have preparedFits : prepared.length ≤ F := by
    rw [preparedShape]
    simp only [List.length_append,List.length_singleton]
    change distanceField.length ≤ X+graphRouteHopPush*H at distanceFits
    change sourceField.length+distanceField.length+scores.length+1 ≤ 3*X+graphRouteHopPush*H+graphRouteScorePush*A+1
    omega
  have reconstructionFits := steinerUnaryScoredPathTime_monotone preparedFits
  change TM2OutputsInTime steinerUnaryGraphShortestPathMachine input (some (steinerUnaryGraphShortestPathAnswer rows source target))
    (steinerUnaryGraphShortestPathTime X)
  apply graphRouteWithin all
  change 2*X+2+H+(distanceField.length+scoreFrame.length+2)+steinerUnaryGraphArcScoresTime scoreFrame.length+
    (2*scores.length+distanceField.length+sourceField.length+4)+(steinerUnaryScoredPathTime prepared.length+1) ≤
    H+A+steinerUnaryScoredPathTime F+3*X+2*F+11
  have totalFrame : sourceField.length+distanceField.length+scores.length+1 ≤ F := by
    simpa only [preparedShape,List.length_append,List.length_singleton] using preparedFits
  omega

private noncomputable def graphRouteFramePolynomial : Polynomial ℕ :=
  Polynomial.C 3*Polynomial.X+Polynomial.C graphRouteHopPush*steinerUnaryGraphHopLookupPolynomial+
    Polynomial.C graphRouteScorePush*steinerUnaryGraphArcScoresMachine_polytime.time+Polynomial.C 1

/-- Verified native shortest paths from the original unary graph frame
with a uniform polynomial in its complete encoded length. -/
noncomputable def steinerUnaryGraphShortestPathMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × Fin n × Fin n =>
        encodeSteinerUnaryGraphShortestPath input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryGraphShortestPathAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryGraphShortestPathMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryGraphHopLookupPolynomial+steinerUnaryGraphArcScoresMachine_polytime.time+
    (steinerUnaryScoredPathMachine_polytime 1).time.comp graphRouteFramePolynomial+
    Polynomial.C 3*Polynomial.X+Polynomial.C 2*graphRouteFramePolynomial+Polynomial.C 11
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp,graphRouteFramePolynomial,graphRouteScoresTime_eval,
      steinerUnaryGraphHopLookupPolynomial_eval,steinerUnaryGraphShortestPathTime,steinerUnaryGraphShortestPathFrameBound,
      steinerUnaryScoredPathMachine_polytime,steinerUnaryScoredPathTime] using
      steinerUnaryGraphShortestPathMachine_run input.2.1 input.2.2.1 input.2.2.2

/-- Decoding the metered search's selected path gives the same native
answer under every vertex code that recovers the original labels. -/
theorem steinerUnaryGraphShortestPathAnswer_eq_binary {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n)
    (code : Fin n → List Bool) (decode : List Bool → ℕ) (roundtrip : ∀ v, decode (code v) = v.val)
    (width : ℕ) (bounded : ∀ v, (code v).length ≤ width) :
    steinerUnaryGraphShortestPathAnswer rows source target =
      encodeSteinerUnaryScoredPathAnswer
        ((binaryShortestPathWithWork (binaryEncodeArcs code rows) (code source) (code target) n).1.map
          (List.map fun arc => (decode arc.1,decode arc.2))) := by
  have injective : Function.Injective code := by
    intro a b equal
    apply Fin.ext
    rw [← roundtrip a,← roundtrip b,equal]
  have same := binaryShortestPathWithWork_eq_hopColumn code injective width bounded rows source target
  simp only [Fintype.card_fin] at same
  rw [same,steinerUnaryGraphShortestPathAnswer]
  cases steinerShortestPathFromHopColumn rows (fun v => hops rows.toFinset v target) source target with
  | none => rfl
  | some path =>
    simp only [Option.map_some]
    have values : (binaryEncodeArcs code path).map (fun arc => (decode arc.1,decode arc.2)) =
        path.map steinerUnaryArcValues := by
      simp only [binaryEncodeArcs,List.map_map,Function.comp_def,roundtrip]
      rfl
    rw [values]

/-- The original unary graph runs for the same certified time with its
result stated directly in terms of the metered search's ordered route. -/
noncomputable def steinerUnaryGraphShortestPathMachine_binary {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n)
    (code : Fin n → List Bool) (decode : List Bool → ℕ) (roundtrip : ∀ v, decode (code v) = v.val)
    (width : ℕ) (bounded : ∀ v, (code v).length ≤ width) :
    let input := encodeSteinerUnaryGraphShortestPath rows source target
    TM2OutputsInTime steinerUnaryGraphShortestPathMachine input
      (some (encodeSteinerUnaryScoredPathAnswer
        ((binaryShortestPathWithWork (binaryEncodeArcs code rows) (code source) (code target) n).1.map
          (List.map fun arc => (decode arc.1,decode arc.2)))))
      (steinerUnaryGraphShortestPathTime input.length) := by
  simpa only [steinerUnaryGraphShortestPathAnswer_eq_binary rows source target code decode roundtrip width bounded] using
    steinerUnaryGraphShortestPathMachine_run rows source target

end OnlineReachabilityPreservers
