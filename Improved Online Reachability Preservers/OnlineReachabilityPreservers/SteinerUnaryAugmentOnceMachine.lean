import OnlineReachabilityPreservers.SteinerUnaryResidualRouteMachine
import OnlineReachabilityPreservers.SteinerUnaryRouteFlowTableMachine

/-! Compute and apply one ordered residual route, and express the exact bounded source loop. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The complete ordered shortest path on the signed table's residual rows. -/
def steinerFlowResidualPath {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n) :
    Option (List (Fin n × Fin n)) :=
  let residual := steinerResidualArcRows rows
  steinerShortestPathFromHopColumn residual (fun vertex => hops residual.toFinset vertex target) source target

theorem steinerFlowResidualPath_self {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (vertex : Fin n) :
    steinerFlowResidualPath rows vertex vertex = some [] := by
  simp [steinerFlowResidualPath,steinerShortestPathFromHopColumn,hops_self,steinerPathFromHopColumn]

theorem steinerUnaryResidualRouteAnswer_path {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) :
    steinerUnaryResidualRouteAnswer rows source target =
      encodeSteinerUnaryScoredPathAnswer ((steinerFlowResidualPath rows source target).map (List.map steinerUnaryArcValues)) := rfl

/-- Send at most the supplied number of units, stopping at the first
missing residual path. Keep the exact original order and signed storage. -/
def steinerFlowAugmentations {n : ℕ} (source target : Fin n) :
    ℕ → List (BinaryCapacityFlowRow (Fin n × Fin n)) → List (BinaryCapacityFlowRow (Fin n × Fin n)) × ℕ
  | 0, rows => (rows,0)
  | fuel+1, rows =>
    match steinerFlowResidualPath rows source target with
    | none => (rows,0)
    | some path =>
      let tail := steinerFlowAugmentations source target fuel (steinerSignedFlowTableOnRoute path rows)
      (tail.1,tail.2+1)

/-- The original table has the same sequence of keys and capacity words at every fuel budget. -/
theorem steinerFlowAugmentations_keys {n : ℕ} (source target : Fin n) (fuel : ℕ)
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    (steinerFlowAugmentations source target fuel rows).1.map (fun row => (row.arc,row.capacity)) =
      rows.map (fun row => (row.arc,row.capacity)) := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih =>
    rw [steinerFlowAugmentations]
    cases steinerFlowResidualPath rows source target with
    | none => rfl
    | some path =>
      exact (ih (steinerSignedFlowTableOnRoute path rows)).trans (steinerSignedFlowTableOnRoute_keys path rows)

/-- At every fuel budget, the typed source loop yields the same signed
words and exact sent count as the bit-metered reference implementation. -/
theorem steinerFlowAugmentations_binary {n : ℕ} (source target : Fin n) (fuel : ℕ)
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (code : Fin n → List Bool)
    (injective : Function.Injective code) (width : ℕ) (bounded : ∀ v, (code v).length ≤ width) :
    let out := steinerFlowAugmentations source target fuel rows
    (binaryUnitAugmentationsWithWork (code source) (code target) n fuel (binaryEncodeCapacityFlowRows code rows)).1 =
      (binaryEncodeCapacityFlowRows code out.1,out.2) := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih =>
    have route : (binaryShortestPathWithWork
        (binaryResidualRowsWithWork (binaryEncodeCapacityFlowRows code rows)).1 (code source) (code target) n).1 =
        (steinerFlowResidualPath rows source target).map (binaryEncodeArcs code) := by
      rw [← steinerResidualArcRows_binary code rows]
      simpa only [Fintype.card_fin,steinerFlowResidualPath] using
        binaryShortestPathWithWork_eq_hopColumn code injective width bounded (steinerResidualArcRows rows) source target
    rw [binaryUnitAugmentationsWithWork,steinerFlowAugmentations,route]
    cases steinerFlowResidualPath rows source target with
    | none => rfl
    | some path =>
      simp only [Option.map_some]
      rw [steinerSignedFlowTableOnRoute_binary path rows code injective width bounded]
      have rest := ih (steinerSignedFlowTableOnRoute path rows)
      exact congrArg (fun step => (step.1,step.2+1)) rest

private abbrev AugmentOnceSymbol := SteinerGraphSeedStartSymbol

/-- Prefix the raw output table with the result of the residual search. -/
def steinerUnaryAugmentOnceFlag (found : Bool) : AugmentOnceSymbol := steinerGraphSeedWordSymbol (some found)

/-- Report whether a route was found and return the exact raw flow table. -/
def steinerUnaryAugmentOnceAnswer {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n) :
    List AugmentOnceSymbol :=
  let out := steinerFlowAugmentations source target 1 rows
  steinerUnaryAugmentOnceFlag (decide (out.2 = 1))::encodeSteinerUnaryResidualGraph out.1

theorem steinerUnaryAugmentOnceAnswer_path {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n) :
    steinerUnaryAugmentOnceAnswer rows source target =
      match steinerFlowResidualPath rows source target with
      | none => steinerUnaryAugmentOnceFlag false::encodeSteinerUnaryResidualGraph rows
      | some path => steinerUnaryAugmentOnceFlag true::steinerUnaryRouteFlowTableAnswer path rows := by
  rw [steinerUnaryAugmentOnceAnswer,steinerFlowAugmentations]
  cases steinerFlowResidualPath rows source target <;> rfl

/-- The empty diagonal route succeeds and leaves every word unchanged. -/
theorem steinerUnaryAugmentOnceAnswer_self {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (vertex : Fin n) :
    steinerUnaryAugmentOnceAnswer rows vertex vertex = steinerUnaryAugmentOnceFlag true::encodeSteinerUnaryResidualGraph rows := by
  rw [steinerUnaryAugmentOnceAnswer_path,steinerFlowResidualPath_self]
  have unchanged : steinerSignedFlowTableOnRoute [] rows = rows := by
    induction rows with
    | nil => rfl
    | cons row rows ih =>
      change row::steinerSignedFlowTableOnRoute [] rows = row::rows
      rw [ih]
  change steinerUnaryAugmentOnceFlag true::encodeSteinerUnaryResidualGraph (steinerSignedFlowTableOnRoute [] rows) = _
  rw [unchanged]

private abbrev AugmentOnceRoute := steinerUnaryResidualRouteMachine
private abbrev AugmentOnceUpdate := steinerUnaryRouteFlowTableMachine
private instance : Fintype AugmentOnceRoute.Λ := AugmentOnceRoute.ΛFin
private instance : Fintype AugmentOnceRoute.σ := AugmentOnceRoute.σFin
private instance : Fintype AugmentOnceUpdate.Λ := AugmentOnceUpdate.ΛFin
private instance : Fintype AugmentOnceUpdate.σ := AugmentOnceUpdate.σFin

private def augmentOnceTally : AugmentOnceSymbol := steinerGraphSeedWordSymbol (some true)
private def augmentOnceEnd : AugmentOnceSymbol := steinerGraphSeedWordSymbol none
private def augmentOnceKey (value : ℕ) : List AugmentOnceSymbol := List.replicate value augmentOnceTally++[augmentOnceEnd]
private def augmentOncePathEnd : AugmentOnceSymbol := steinerSeedIndexFieldEnd true

/-- The original demand and flow frame are the inputs to one unit step. -/
def encodeSteinerUnaryAugmentOnce {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n) :
    List AugmentOnceSymbol :=
  encodeSteinerUnaryResidualRoute rows source target

private def augmentOncePathWord {n : ℕ} (path : List (Fin n × Fin n)) : List AugmentOnceSymbol :=
  (encodeSteinerUnaryArcRows (path.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol

private inductive AugmentOnceMove where
  | archiveFlow | feedQuery | archivePath | feedTable | feedPath | restoreFailure
  deriving DecidableEq

private instance : Fintype AugmentOnceMove where
  elems := {.archiveFlow,.feedQuery,.archivePath,.feedTable,.feedPath,.restoreFailure}
  complete := by intro part; cases part <;> simp

private inductive AugmentOnceLabel where
  | key (source : Bool) | move (part : AugmentOnceMove) | inspect
  | route (label : AugmentOnceRoute.Λ) | update (label : AugmentOnceUpdate.Λ) | finish
  deriving Fintype

private inductive AugmentOncePort where
  | input | path | table | answer | queryCopy | rawFlow | routeCopy
  deriving DecidableEq

private def augmentOnceSlot : AugmentOncePort → Fin 37
  | .input => 3
  | .path => 5
  | .table => 11
  | .answer => 0
  | .queryCopy => 34
  | .rawFlow => 35
  | .routeCopy => 36

private abbrev AugmentOnceRegister := Option AugmentOnceSymbol × AugmentOnceRoute.σ × AugmentOnceUpdate.σ
private abbrev AugmentOnceCode := StackMachineTag.Program (Fin 37) AugmentOnceSymbol AugmentOnceLabel AugmentOnceRegister

private def augmentOnceInitial : AugmentOnceRegister := (none,AugmentOnceRoute.initialState,AugmentOnceUpdate.initialState)
private def augmentOnceNext (label : AugmentOnceLabel) : AugmentOnceCode := load (fun _ => augmentOnceInitial) (goto fun _ => label)
private def augmentOnceStop : AugmentOnceCode := load (fun _ => augmentOnceInitial) halt
private def augmentOncePop (port : AugmentOncePort) (rest : AugmentOnceCode) : AugmentOnceCode :=
  pop (augmentOnceSlot port) (fun _ word => (word,AugmentOnceRoute.initialState,AugmentOnceUpdate.initialState)) rest

private def augmentOnceKeep (ports : List AugmentOncePort) (rest : AugmentOnceCode) : AugmentOnceCode :=
  ports.foldr (fun port code => push (augmentOnceSlot port) (fun r => r.1.getD augmentOnceEnd) code) rest

private def augmentOnceRouteStart : AugmentOnceLabel := .route AugmentOnceRoute.main
private def augmentOnceUpdateStart : AugmentOnceLabel := .update AugmentOnceUpdate.main

private def augmentOnceMoveFrom : AugmentOnceMove → AugmentOncePort
  | .archiveFlow => .input
  | .feedQuery => .queryCopy
  | .archivePath => .path
  | .feedTable | .restoreFailure => .rawFlow
  | .feedPath => .routeCopy

private def augmentOnceMoveTo : AugmentOnceMove → List AugmentOncePort
  | .archiveFlow => [.queryCopy,.rawFlow]
  | .feedQuery => [.input]
  | .archivePath => [.routeCopy]
  | .feedTable | .feedPath => [.table]
  | .restoreFailure => [.answer]

private def augmentOnceMoveNext : AugmentOnceMove → Option AugmentOnceLabel
  | .archiveFlow => some (.move .feedQuery)
  | .feedQuery => some augmentOnceRouteStart
  | .archivePath => some (.move .feedTable)
  | .feedTable => some (.move .feedPath)
  | .feedPath => some augmentOnceUpdateStart
  | .restoreFailure => none

private def augmentOnceMovePrefix : AugmentOnceMove → Option (AugmentOncePort × AugmentOnceSymbol)
  | .feedTable => some (.table,augmentOncePathEnd)
  | .restoreFailure => some (.answer,steinerUnaryAugmentOnceFlag false)
  | _ => none

private def augmentOnceMoveEnd (part : AugmentOnceMove) : AugmentOnceCode :=
  let next := (augmentOnceMoveNext part).elim augmentOnceStop augmentOnceNext
  (augmentOnceMovePrefix part).elim next (fun (port,symbol) => push (augmentOnceSlot port) (fun _ => symbol) next)

private def augmentOnceRouteTag :
    StackMachineTag AugmentOnceSymbol AugmentOnceSymbol AugmentOnceRoute.Λ AugmentOnceLabel
      AugmentOnceRoute.σ AugmentOnceRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,AugmentOnceUpdate.initialState)
  readRegister r := r.2.1
  writeLabel := .route
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def augmentOnceUpdateTag :
    StackMachineTag AugmentOnceSymbol AugmentOnceSymbol AugmentOnceUpdate.Λ AugmentOnceLabel
      AugmentOnceUpdate.σ AugmentOnceRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,AugmentOnceRoute.initialState,r)
  readRegister r := r.2.2
  writeLabel := .update
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def augmentOnceSlots {k : ℕ} (upper : k ≤ 37) : Fin k ↪ Fin 37 where
  toFun i := ⟨i.val,i.isLt.trans_le upper⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 37 → ℕ) same)

private def augmentOnceRouteSlots : Fin 34 ↪ Fin 37 := augmentOnceSlots (by decide)
private def augmentOnceUpdateSlots : Fin 20 ↪ Fin 37 := augmentOnceSlots (by decide)

private def augmentOnceRouteCode : AugmentOnceLabel →
    StackMachineTag.Program (Fin 34) AugmentOnceSymbol AugmentOnceLabel AugmentOnceRegister
  | .route label => augmentOnceRouteTag.returningStatement .inspect (AugmentOnceRoute.m label)
  | _ => halt

private def augmentOnceUpdateCode : AugmentOnceLabel →
    StackMachineTag.Program (Fin 20) AugmentOnceSymbol AugmentOnceLabel AugmentOnceRegister
  | .update label => augmentOnceUpdateTag.returningStatement .finish (AugmentOnceUpdate.m label)
  | _ => halt

private def augmentOnceAfterKey (source : Bool) : AugmentOnceLabel :=
  if source then .move .archiveFlow else .key true

private def augmentOnceProgram : AugmentOnceLabel → AugmentOnceCode
  | .key source => augmentOncePop .input <| augmentOnceKeep [.queryCopy] <|
      branch (fun r => decide (r.1 = some augmentOnceEnd))
        (augmentOnceNext (augmentOnceAfterKey source)) (augmentOnceNext (.key source))
  | .move part => augmentOncePop (augmentOnceMoveFrom part) <|
      branch (fun r => r.1.isSome)
        (augmentOnceKeep (augmentOnceMoveTo part) (augmentOnceNext (.move part))) (augmentOnceMoveEnd part)
  | .inspect => augmentOncePop .path <|
      branch (fun r => r.1.isSome) (augmentOnceNext (.move .archivePath)) (augmentOnceNext (.move .restoreFailure))
  | .route label => StackIndexEmbedding.statement augmentOnceRouteSlots (augmentOnceRouteCode (.route label))
  | .update label => StackIndexEmbedding.statement augmentOnceUpdateSlots (augmentOnceUpdateCode (.update label))
  | .finish => push (augmentOnceSlot .answer) (fun _ => steinerUnaryAugmentOnceFlag true) augmentOnceStop

/-- Find one residual route and update the complete raw flow table.
The first output symbol distinguishes the unreachable case from success. -/
abbrev steinerUnaryAugmentOnceMachine : FinTM2 where
  K := Fin 37
  k₀ := 3
  k₁ := 0
  Γ _ := AugmentOnceSymbol
  Λ := AugmentOnceLabel
  main := .key false
  σ := AugmentOnceRegister
  initialState := augmentOnceInitial
  m := augmentOnceProgram

@[ext]
private structure AugmentOnceWords where
  input : List AugmentOnceSymbol := []
  path : List AugmentOnceSymbol := []
  table : List AugmentOnceSymbol := []
  answer : List AugmentOnceSymbol := []
  queryCopy : List AugmentOnceSymbol := []
  rawFlow : List AugmentOnceSymbol := []
  routeCopy : List AugmentOnceSymbol := []

private def augmentOnceGet (words : AugmentOnceWords) : AugmentOncePort → List AugmentOnceSymbol
  | .input => words.input
  | .path => words.path
  | .table => words.table
  | .answer => words.answer
  | .queryCopy => words.queryCopy
  | .rawFlow => words.rawFlow
  | .routeCopy => words.routeCopy

private def augmentOncePut (words : AugmentOnceWords) (port : AugmentOncePort) (word : List AugmentOnceSymbol) : AugmentOnceWords :=
  match port with
  | .input => {words with input := word}
  | .path => {words with path := word}
  | .table => {words with table := word}
  | .answer => {words with answer := word}
  | .queryCopy => {words with queryCopy := word}
  | .rawFlow => {words with rawFlow := word}
  | .routeCopy => {words with routeCopy := word}

private def augmentOnceTapes (w : AugmentOnceWords) (i : Fin 37) : List AugmentOnceSymbol :=
  if i = 3 then w.input else if i = 5 then w.path else if i = 11 then w.table else if i = 0 then w.answer
  else if i = 34 then w.queryCopy else if i = 35 then w.rawFlow else if i = 36 then w.routeCopy else []

private def augmentOnceCfg (label : Option AugmentOnceLabel) (words : AugmentOnceWords) : steinerUnaryAugmentOnceMachine.Cfg :=
  ⟨label,augmentOnceInitial,augmentOnceTapes words⟩

private abbrev AugmentOnceRun (a b : steinerUnaryAugmentOnceMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryAugmentOnceMachine.step a (some b) time

private def augmentOnceOne {a b : steinerUnaryAugmentOnceMachine.Cfg}
    (step : steinerUnaryAugmentOnceMachine.step a = some b) : AugmentOnceRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def augmentOnceThen {a b c : steinerUnaryAugmentOnceMachine.Cfg} {x y : ℕ}
    (first : AugmentOnceRun a b x) (second : AugmentOnceRun b c y) : AugmentOnceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def augmentOnceWithin {a b : steinerUnaryAugmentOnceMachine.Cfg} {x y : ℕ}
    (run : AugmentOnceRun a b x) (fits : x ≤ y) : AugmentOnceRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem augmentOnceRead (words : AugmentOnceWords) (port : AugmentOncePort) :
    augmentOnceTapes words (augmentOnceSlot port) = augmentOnceGet words port := by
  cases port <;> rfl

private theorem augmentOnceWrite (words : AugmentOnceWords) (port : AugmentOncePort) (data : List AugmentOnceSymbol) :
    Function.update (augmentOnceTapes words) (augmentOnceSlot port) data =
      augmentOnceTapes (augmentOncePut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem augmentOnceGetPut (words : AugmentOnceWords) (port read : AugmentOncePort) (data : List AugmentOnceSymbol) :
    augmentOnceGet (augmentOncePut words port data) read = if read = port then data else augmentOnceGet words read := by
  cases port <;> cases read <;> rfl

private theorem augmentOncePutPut (words : AugmentOnceWords) (port : AugmentOncePort)
    (first second : List AugmentOnceSymbol) :
    augmentOncePut (augmentOncePut words port first) port second = augmentOncePut words port second := by
  cases port <;> rfl

private theorem augmentOnceWordsEq {a b : AugmentOnceWords} (equal : ∀ port, augmentOnceGet a port = augmentOnceGet b port) :
    a = b :=
  AugmentOnceWords.ext (equal .input) (equal .path) (equal .table) (equal .answer) (equal .queryCopy) (equal .rawFlow) (equal .routeCopy)

private def augmentOncePrepend (ports : List AugmentOncePort) (data : List AugmentOnceSymbol)
    (words : AugmentOnceWords) : AugmentOnceWords :=
  ports.foldl (fun ws port => augmentOncePut ws port (data++augmentOnceGet ws port)) words

private theorem augmentOncePrependRead (ports : List AugmentOncePort) (unique : ports.Nodup)
    (data : List AugmentOnceSymbol) (words : AugmentOnceWords) (port : AugmentOncePort) :
    augmentOnceGet (augmentOncePrepend ports data words) port =
      if port ∈ ports then data++augmentOnceGet words port else augmentOnceGet words port := by
  induction ports generalizing words with
  | nil => simp [augmentOncePrepend]
  | cons first rest ih =>
    let next := augmentOncePut words first (data++augmentOnceGet words first)
    have separate := List.nodup_cons.mp unique
    change augmentOnceGet (augmentOncePrepend rest data next) port =
      if port ∈ first::rest then data++augmentOnceGet words port else augmentOnceGet words port
    rw [ih separate.2,augmentOnceGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem augmentOncePrependEmpty (ports : List AugmentOncePort) (unique : ports.Nodup) (words : AugmentOnceWords) :
    augmentOncePrepend ports [] words = words := by
  apply augmentOnceWordsEq
  intro port
  simp only [augmentOncePrependRead ports unique,List.nil_append,ite_self]

private theorem augmentOncePrependAppend (ports : List AugmentOncePort) (unique : ports.Nodup)
    (first second : List AugmentOnceSymbol) (words : AugmentOnceWords) :
    augmentOncePrepend ports first (augmentOncePrepend ports second words) = augmentOncePrepend ports (first++second) words := by
  apply augmentOnceWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [augmentOncePrependRead ports unique,present,List.append_assoc]

private theorem augmentOncePrependWrite (ports : List AugmentOncePort) (unique : ports.Nodup)
    (part : AugmentOncePort) (apart : part ∉ ports) (prefixWord data : List AugmentOnceSymbol) (words : AugmentOnceWords) :
    augmentOncePrepend ports prefixWord (augmentOncePut words part data) =
      augmentOncePut (augmentOncePrepend ports prefixWord words) part data := by
  apply augmentOnceWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [augmentOncePrependRead ports unique,augmentOnceGetPut,apart]
  · simp [augmentOncePrependRead ports unique,augmentOnceGetPut,same]

private theorem augmentOnceKeepStepAux (ports : List AugmentOncePort) (symbol : AugmentOnceSymbol)
    (rest : AugmentOnceCode) (words : AugmentOnceWords) :
    TM2.stepAux (augmentOnceKeep ports rest)
        (some symbol,AugmentOnceRoute.initialState,AugmentOnceUpdate.initialState)
        (augmentOnceTapes words) =
      TM2.stepAux rest
        (some symbol,AugmentOnceRoute.initialState,AugmentOnceUpdate.initialState)
        (augmentOnceTapes (augmentOncePrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (augmentOnceKeep ports rest) _ (Function.update (augmentOnceTapes words) (augmentOnceSlot port)
        (symbol::augmentOnceTapes words (augmentOnceSlot port))) = _
    rw [augmentOnceRead,augmentOnceWrite]
    exact ih _

private theorem augmentOnceMoveUnique (part : AugmentOnceMove) : (augmentOnceMoveTo part).Nodup := by
  cases part <;> decide

private theorem augmentOnceMoveApart (part : AugmentOnceMove) : augmentOnceMoveFrom part ∉ augmentOnceMoveTo part := by
  cases part <;> decide

private def augmentOnceFinalWords (part : AugmentOnceMove) (words : AugmentOnceWords) : AugmentOnceWords :=
  (augmentOnceMovePrefix part).elim words fun (port,symbol) => augmentOncePut words port (symbol::augmentOnceGet words port)

private theorem augmentOnceMoveOne (part : AugmentOnceMove) (symbol : AugmentOnceSymbol) (tail : List AugmentOnceSymbol)
    (words : AugmentOnceWords) :
    steinerUnaryAugmentOnceMachine.step
      (augmentOnceCfg (some (.move part)) (augmentOncePut words (augmentOnceMoveFrom part) (symbol::tail))) =
      some (augmentOnceCfg (some (.move part))
        (augmentOncePut (augmentOncePrepend (augmentOnceMoveTo part) [symbol] words) (augmentOnceMoveFrom part) tail)) := by
  change some (TM2.stepAux (augmentOnceProgram (.move part)) augmentOnceInitial
    (augmentOnceTapes (augmentOncePut words (augmentOnceMoveFrom part) (symbol::tail)))) = _
  simp only [augmentOnceProgram,augmentOncePop,TM2.stepAux,augmentOnceRead,augmentOnceGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,augmentOnceWrite,augmentOncePutPut]
  rw [augmentOnceKeepStepAux,augmentOncePrependWrite _ (augmentOnceMoveUnique part) _ (augmentOnceMoveApart part)]
  rfl

private theorem augmentOnceMoveLast (part : AugmentOnceMove) (words : AugmentOnceWords) :
    steinerUnaryAugmentOnceMachine.step
      (augmentOnceCfg (some (.move part)) (augmentOncePut words (augmentOnceMoveFrom part) [])) =
      some (augmentOnceCfg (augmentOnceMoveNext part) (augmentOnceFinalWords part (augmentOncePut words (augmentOnceMoveFrom part) []))) := by
  change some (TM2.stepAux (augmentOnceProgram (.move part)) augmentOnceInitial
    (augmentOnceTapes (augmentOncePut words (augmentOnceMoveFrom part) []))) = _
  simp only [augmentOnceProgram,augmentOncePop,TM2.stepAux,augmentOnceRead,augmentOnceGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,augmentOnceWrite,augmentOncePutPut]
  unfold augmentOnceMoveEnd augmentOnceFinalWords
  cases chosen : augmentOnceMovePrefix part with
  | none => cases augmentOnceMoveNext part <;> rfl
  | some pair =>
    obtain ⟨port,symbol⟩ := pair
    change some (TM2.stepAux ((augmentOnceMoveNext part).elim augmentOnceStop augmentOnceNext) augmentOnceInitial
      (Function.update _ _ _)) = _
    rw [augmentOnceWrite]
    simp only [augmentOnceRead]
    cases augmentOnceMoveNext part <;> rfl

private def augmentOnceMove (part : AugmentOnceMove) (word : List AugmentOnceSymbol) (words : AugmentOnceWords) :
    AugmentOnceRun (augmentOnceCfg (some (.move part)) (augmentOncePut words (augmentOnceMoveFrom part) word))
      (augmentOnceCfg (augmentOnceMoveNext part) (augmentOnceFinalWords part (augmentOncePut
        (augmentOncePrepend (augmentOnceMoveTo part) word.reverse words) (augmentOnceMoveFrom part) []))) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,augmentOncePrependEmpty _ (augmentOnceMoveUnique part)]
    exact augmentOnceOne (augmentOnceMoveLast part words)
  | cons symbol word ih =>
    have first := augmentOnceOne (augmentOnceMoveOne part symbol word words)
    have all := augmentOnceThen first (ih (augmentOncePrepend (augmentOnceMoveTo part) [symbol] words))
    rw [augmentOncePrependAppend _ (augmentOnceMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem augmentOnceKeyStep (source last : Bool) (word : List AugmentOnceSymbol) (words : AugmentOnceWords) :
    let symbol := if last then augmentOnceEnd else augmentOnceTally
    steinerUnaryAugmentOnceMachine.step (augmentOnceCfg (some (.key source)) {words with input := symbol::word}) =
      some (augmentOnceCfg (some (if last then augmentOnceAfterKey source else .key source))
        {words with input := word,queryCopy := symbol::words.queryCopy}) := by
  cases last with
  | false =>
    change some (⟨some (.key source),augmentOnceInitial,Function.update (Function.update
      (augmentOnceTapes {words with input := augmentOnceTally::word}) (augmentOnceSlot .input) word)
      (augmentOnceSlot .queryCopy) (augmentOnceTally::words.queryCopy)⟩ : steinerUnaryAugmentOnceMachine.Cfg) = _
    rw [augmentOnceWrite,augmentOnceWrite]
    rfl
  | true =>
    change some (⟨some (augmentOnceAfterKey source),augmentOnceInitial,Function.update (Function.update
      (augmentOnceTapes {words with input := augmentOnceEnd::word}) (augmentOnceSlot .input) word)
      (augmentOnceSlot .queryCopy) (augmentOnceEnd::words.queryCopy)⟩ : steinerUnaryAugmentOnceMachine.Cfg) = _
    rw [augmentOnceWrite,augmentOnceWrite]
    rfl

private theorem augmentOnceKeySucc (value : ℕ) : augmentOnceKey (value+1) = augmentOnceTally::augmentOnceKey value := by
  simp only [augmentOnceKey,List.replicate_succ,List.cons_append]

private theorem augmentOnceKeyLength (value : ℕ) : (augmentOnceKey value).length = value+1 := by
  simp only [augmentOnceKey,List.length_append,List.length_replicate,List.length_singleton]

private def augmentOnceReadKey (source : Bool) (value : ℕ) (word : List AugmentOnceSymbol) (words : AugmentOnceWords) :
    AugmentOnceRun (augmentOnceCfg (some (.key source)) {words with input := augmentOnceKey value++word})
      (augmentOnceCfg (some (augmentOnceAfterKey source))
        {words with input := word,queryCopy := (augmentOnceKey value).reverse++words.queryCopy}) (value+1) := by
  induction value generalizing words with
  | zero => exact augmentOnceOne (augmentOnceKeyStep source true word words)
  | succ value ih =>
    have first := augmentOnceOne (augmentOnceKeyStep source false (augmentOnceKey value++word) words)
    have tail := ih {words with queryCopy := augmentOnceTally::words.queryCopy}
    have all := augmentOnceThen first tail
    simpa only [augmentOnceKeySucc,Bool.false_eq_true,ite_false,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append,Nat.add_comm] using all

private theorem augmentOnceInspect (word : List AugmentOnceSymbol) (words : AugmentOnceWords) :
    steinerUnaryAugmentOnceMachine.step (augmentOnceCfg (some .inspect) {words with path := word}) =
      some (augmentOnceCfg (some (if word.isEmpty then .move .restoreFailure else .move .archivePath))
        {words with path := word.tail}) := by
  cases word <;>
    change some (⟨some (.move _),augmentOnceInitial,Function.update (augmentOnceTapes {words with path := _})
      (augmentOnceSlot .path) _⟩ : steinerUnaryAugmentOnceMachine.Cfg) = _ <;>
    rw [augmentOnceWrite] <;> rfl

private theorem augmentOnceInit (word : List AugmentOnceSymbol) :
    initList steinerUnaryAugmentOnceMachine word = augmentOnceCfg (some (.key false)) {input := word} := by
  apply congrArg (fun stk : Fin 37 → List AugmentOnceSymbol =>
    (⟨some (.key false),augmentOnceInitial,stk⟩ : steinerUnaryAugmentOnceMachine.Cfg))
  funext i
  simp [steinerUnaryAugmentOnceMachine,augmentOnceTapes]

private theorem augmentOnceHalt (word : List AugmentOnceSymbol) :
    haltList steinerUnaryAugmentOnceMachine word = augmentOnceCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 37 → List AugmentOnceSymbol =>
    (⟨none,augmentOnceInitial,stk⟩ : steinerUnaryAugmentOnceMachine.Cfg))
  funext i
  by_cases out : i = 0
  · subst i; rfl
  · simp [steinerUnaryAugmentOnceMachine,augmentOnceTapes,out]

private def augmentOncePrepare (target source : ℕ) (flow : List AugmentOnceSymbol) :
    let input := augmentOnceKey target++(augmentOnceKey source++flow)
    AugmentOnceRun (initList steinerUnaryAugmentOnceMachine input)
      (augmentOnceCfg (some augmentOnceRouteStart) {input := input,rawFlow := flow.reverse}) (2*input.length+2) := by
  let T := augmentOnceKey target
  let S := augmentOnceKey source
  let Q := T++(S++flow)
  have readTarget := augmentOnceReadKey false target (S++flow) {}
  have readSource := augmentOnceReadKey true source flow {queryCopy := T.reverse}
  have archive := augmentOnceMove .archiveFlow flow {queryCopy := S.reverse++T.reverse}
  have feed := augmentOnceMove .feedQuery (flow.reverse++(S.reverse++T.reverse)) {rawFlow := flow.reverse}
  simp only [augmentOnceAfterKey,Bool.false_eq_true,ite_false,ite_true,List.append_nil] at readTarget readSource
  simp only [augmentOnceMoveFrom,augmentOnceMoveTo,augmentOnceMoveNext,augmentOnceFinalWords,augmentOnceMovePrefix,
    Option.elim_none,augmentOncePut,augmentOnceGet,augmentOncePrepend,List.foldl_cons,List.foldl_nil,List.append_nil,
    List.reverse_append,List.reverse_reverse,List.append_assoc] at archive feed
  have all := augmentOnceThen (augmentOnceThen (augmentOnceThen readTarget readSource) archive) feed
  change AugmentOnceRun (initList steinerUnaryAugmentOnceMachine Q)
    (augmentOnceCfg (some augmentOnceRouteStart) {input := Q,rawFlow := flow.reverse}) _
  rw [augmentOnceInit]
  apply augmentOnceWithin all
  change target+1+(source+1)+(flow.length+1)+((flow.reverse++(S.reverse++T.reverse)).length+1) ≤ 2*Q.length+2
  simp only [Q,T,S,List.length_append,List.length_reverse,augmentOnceKeyLength]
  omega

private def augmentOnceFeed (path flow : List AugmentOnceSymbol) :
    AugmentOnceRun (augmentOnceCfg (some (.move .archivePath)) {path := path,rawFlow := flow.reverse})
      (augmentOnceCfg (some augmentOnceUpdateStart) {table := path++augmentOncePathEnd::flow})
      (2*path.length+flow.length+3) := by
  have archive := augmentOnceMove .archivePath path {rawFlow := flow.reverse}
  have feedTable := augmentOnceMove .feedTable flow.reverse {routeCopy := path.reverse}
  have feedPath := augmentOnceMove .feedPath path.reverse {table := augmentOncePathEnd::flow}
  simp only [augmentOnceMoveFrom,augmentOnceMoveTo,augmentOnceMoveNext,augmentOnceFinalWords,augmentOnceMovePrefix,
    Option.elim_none,Option.elim_some,augmentOncePut,augmentOnceGet,augmentOncePrepend,List.foldl_cons,List.foldl_nil,
    List.append_nil,List.reverse_reverse,List.length_reverse] at archive feedTable feedPath
  apply augmentOnceWithin (augmentOnceThen (augmentOnceThen archive feedTable) feedPath)
  omega

private def augmentOnceFailed (flow : List AugmentOnceSymbol) :
    AugmentOnceRun (augmentOnceCfg (some (.move .restoreFailure)) {rawFlow := flow.reverse})
      (haltList steinerUnaryAugmentOnceMachine (steinerUnaryAugmentOnceFlag false::flow)) (flow.length+1) := by
  have restore := augmentOnceMove .restoreFailure flow.reverse {}
  rw [augmentOnceHalt]
  simpa only [augmentOnceMoveFrom,augmentOnceMoveTo,augmentOnceMoveNext,augmentOnceFinalWords,augmentOnceMovePrefix,
    Option.elim_some,augmentOncePut,augmentOnceGet,augmentOncePrepend,List.foldl_cons,List.foldl_nil,
    List.append_nil,List.reverse_reverse,List.length_reverse] using restore

private theorem augmentOnceFinished (output : List AugmentOnceSymbol) :
    steinerUnaryAugmentOnceMachine.step (augmentOnceCfg (some .finish) {answer := output}) =
      some (haltList steinerUnaryAugmentOnceMachine (steinerUnaryAugmentOnceFlag true::output)) := by
  rw [augmentOnceHalt]
  change some (⟨none,augmentOnceInitial,Function.update (augmentOnceTapes {answer := output})
    (augmentOnceSlot .answer) (steinerUnaryAugmentOnceFlag true::output)⟩ : steinerUnaryAugmentOnceMachine.Cfg) = _
  rw [augmentOnceWrite]
  rfl

private theorem augmentOnceExtraBelow (rawFlow : List AugmentOnceSymbol) (i : Fin 37) (below : i.val < 34) :
    augmentOnceTapes {rawFlow := rawFlow} i = [] := by
  have apart (j : Fin 37) (above : 34 ≤ j.val) : i ≠ j := by
    intro same; subst j; omega
  simp only [augmentOnceTapes,apart 34 (by decide),apart 35 (by decide),apart 36 (by decide),ite_false,ite_self]

private noncomputable def augmentOnceMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 37)
    (tag : StackMachineTag AugmentOnceSymbol AugmentOnceSymbol L AugmentOnceLabel R AugmentOnceRegister)
    (returnTo : AugmentOnceLabel) (rawFlow : List AugmentOnceSymbol)
    (c : Turing.TM2.Cfg (fun _ : Fin k => AugmentOnceSymbol) L R) : steinerUnaryAugmentOnceMachine.Cfg :=
  StackIndexEmbedding.configuration slot (augmentOnceTapes {rawFlow := rawFlow})
    (tag.returningConfiguration returnTo c)

private noncomputable def augmentOnceMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 37)
    (tag : StackMachineTag AugmentOnceSymbol AugmentOnceSymbol L AugmentOnceLabel R AugmentOnceRegister)
    (returnTo : AugmentOnceLabel) (rawFlow : List AugmentOnceSymbol)
    (base : L → StackMachineTag.Program (Fin k) AugmentOnceSymbol L R)
    (code : AugmentOnceLabel → StackMachineTag.Program (Fin k) AugmentOnceSymbol AugmentOnceLabel AugmentOnceRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, augmentOnceProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => AugmentOnceSymbol) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    AugmentOnceRun (augmentOnceMounted slot tag returnTo rawFlow a)
      (augmentOnceMounted slot tag returnTo rawFlow b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => AugmentOnceSymbol) L R} (step : TM2.step base c = some d) :
      steinerUnaryAugmentOnceMachine.step (augmentOnceMounted slot tag returnTo rawFlow c) =
        some (augmentOnceMounted slot tag returnTo rawFlow d) := by
    have ret := tag.step_embedded_return returnTo tagged step
    have lift := StackIndexEmbedding.step_on slot (base := code) (augmentOnceTapes {rawFlow := rawFlow})
      (tag.returningConfiguration returnTo c)
    rw [ret] at lift
    rcases c with ⟨label,r,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lift
      rw [← mounted l] at lift
      exact lift
  have trace := iterate_map_some (augmentOnceMounted slot tag returnTo rawFlow) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem augmentOnceMountedTapes {k : ℕ} (slot : Fin k ↪ Fin 37) (below : ∀ i, (slot i).val < 34)
    (port : Fin k) (word rawFlow : List AugmentOnceSymbol)
    (active : Fin k → List AugmentOnceSymbol) (shape : ∀ i, active i = if i = port then word else []) :
    StackIndexEmbedding.tapesAt slot active (augmentOnceTapes {rawFlow := rawFlow}) =
      Function.update (augmentOnceTapes {rawFlow := rawFlow}) (slot port) word := by
  funext i
  by_cases used : ∃ j, slot j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = port
    · subst j; simp
    · rw [Function.update_of_ne (slot.injective.ne equal),ite_eq_right equal,augmentOnceExtraBelow _ _ (below j)]
  · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem augmentOnceBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 37) (below : ∀ i, (slot i).val < 34)
    (tag : StackMachineTag AugmentOnceSymbol AugmentOnceSymbol L AugmentOnceLabel R AugmentOnceRegister)
    (returnTo label : AugmentOnceLabel) (rawFlow : List AugmentOnceSymbol)
    (words : AugmentOnceWords) (port : Fin k) (word : List AugmentOnceSymbol)
    (c : Turing.TM2.Cfg (fun _ : Fin k => AugmentOnceSymbol) L R)
    (labelEq : (tag.returningConfiguration returnTo c).l = some label)
    (registerEq : tag.writeRegister c.var = augmentOnceInitial)
    (tapesEq : ∀ i, (c.stk i).map tag.writeSymbol = if i = port then word else [])
    (wordAt : Function.update (augmentOnceTapes {rawFlow := rawFlow}) (slot port) word = augmentOnceTapes words) :
    augmentOnceMounted slot tag returnTo rawFlow c = augmentOnceCfg (some label) words := by
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (augmentOnceTapes {rawFlow := rawFlow})⟩ :
    steinerUnaryAugmentOnceMachine.Cfg) = _
  rw [labelEq,registerEq,augmentOnceMountedTapes slot below port word rawFlow _ tapesEq,wordAt]
  rfl

private noncomputable def augmentOnceRouteRun (rawFlow : List AugmentOnceSymbol)
    {input output : List AugmentOnceSymbol} {time : ℕ} (run : TM2OutputsInTime AugmentOnceRoute input (some output) time) :
    AugmentOnceRun (augmentOnceCfg (some augmentOnceRouteStart) {input := input,rawFlow := rawFlow})
      (augmentOnceCfg (some .inspect) {path := output,rawFlow := rawFlow}) time := by
  have below (i : Fin 34) : (augmentOnceRouteSlots i).val < 34 := i.isLt
  have beginRoute := augmentOnceBoundary augmentOnceRouteSlots below augmentOnceRouteTag .inspect augmentOnceRouteStart
    rawFlow {input := input,rawFlow := rawFlow} 3 input (initList AugmentOnceRoute input) rfl rfl (by
      intro i
      change ((initList AugmentOnceRoute input).stk i).map id = _
      rw [List.map_id]
      rfl) (augmentOnceWrite {rawFlow := rawFlow} .input input)
  have done := augmentOnceBoundary augmentOnceRouteSlots below augmentOnceRouteTag .inspect .inspect
    rawFlow {path := output,rawFlow := rawFlow} 5 output (haltList AugmentOnceRoute output) rfl rfl (by
      intro i
      change ((haltList AugmentOnceRoute output).stk i).map id = _
      rw [List.map_id]
      rfl) (augmentOnceWrite {rawFlow := rawFlow} .path output)
  have lifted := augmentOnceMountRun augmentOnceRouteSlots augmentOnceRouteTag .inspect rawFlow AugmentOnceRoute.m
    augmentOnceRouteCode (fun _ => rfl) (fun _ => rfl) run
  rw [beginRoute,done] at lifted
  exact lifted

private noncomputable def augmentOnceUpdateRun
    {input output : List AugmentOnceSymbol} {time : ℕ} (run : TM2OutputsInTime AugmentOnceUpdate input (some output) time) :
    AugmentOnceRun (augmentOnceCfg (some augmentOnceUpdateStart) {table := input})
      (haltList steinerUnaryAugmentOnceMachine (steinerUnaryAugmentOnceFlag true::output)) (time+1) := by
  have below (i : Fin 20) : (augmentOnceUpdateSlots i).val < 34 := i.isLt.trans_le (by decide)
  have beginUpdate := augmentOnceBoundary augmentOnceUpdateSlots below augmentOnceUpdateTag .finish augmentOnceUpdateStart
    [] {table := input} 11 input (initList AugmentOnceUpdate input) rfl rfl (by
      intro i
      change ((initList AugmentOnceUpdate input).stk i).map id = _
      rw [List.map_id]
      rfl) (augmentOnceWrite {} .table input)
  have done := augmentOnceBoundary augmentOnceUpdateSlots below augmentOnceUpdateTag .finish .finish
    [] {answer := output} 0 output (haltList AugmentOnceUpdate output) rfl rfl (by
      intro i
      change ((haltList AugmentOnceUpdate output).stk i).map id = _
      rw [List.map_id]
      rfl) (augmentOnceWrite {} .answer output)
  have lifted := augmentOnceMountRun augmentOnceUpdateSlots augmentOnceUpdateTag .finish [] AugmentOnceUpdate.m
    augmentOnceUpdateCode (fun _ => rfl) (fun _ => rfl) run
  rw [beginUpdate,done] at lifted
  exact augmentOnceThen lifted (augmentOnceOne (augmentOnceFinished output))

private theorem augmentOncePathWord_length {n : ℕ} (path : List (Fin n × Fin n)) :
    (augmentOncePathWord path).length ≤ 2*n*path.length := by
  induction path with
  | nil => simp [augmentOncePathWord,encodeSteinerUnaryArcRows,encodeSteinerUnaryEndpointValues]
  | cons arc path ih =>
    obtain ⟨a,b⟩ := arc
    have aFits := a.isLt
    have bFits := b.isLt
    unfold augmentOncePathWord at ih ⊢
    simp only [List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,List.length_map,List.length_append,
      List.length_replicate,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

private theorem augmentOncePathLength {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) (path : List (Fin n × Fin n)) (found : steinerFlowResidualPath rows source target = some path) :
    path.length ≤ n+1 := by
  let residual := steinerResidualArcRows rows
  have spec := steinerShortestPathFromHopColumn_spec residual (fun v => hops residual.toFinset v target) source target (fun _ => rfl)
  change (steinerFlowResidualPath rows source target = none ∧ _) ∨
    (∃ picked, steinerFlowResidualPath rows source target = some picked ∧ _) at spec
  rw [found] at spec
  rcases spec with ⟨no,_⟩ | ⟨picked,equal,_,length,_⟩
  · contradiction
  · cases Option.some.inj equal
    simpa only [length,Fintype.card_fin] using steinerHops_le_cap residual.toFinset source target

private theorem augmentOnceInputShape {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n) :
    encodeSteinerUnaryAugmentOnce rows source target =
      augmentOnceKey target.val++(augmentOnceKey source.val++encodeSteinerUnaryResidualGraph rows) := by
  change augmentOnceKey target.val++augmentOnceKey source.val++encodeSteinerUnaryResidualGraph rows = _
  exact List.append_assoc _ _ _

/-- The demand is two unary keys, followed directly by the reusable raw flow table. -/
theorem encodeSteinerUnaryAugmentOnce_eq {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n) :
    encodeSteinerUnaryAugmentOnce rows source target =
      (encodeSteinerUnaryRoundPriorVector [target.val,source.val]).map (Sum.inr ∘ Sum.inr)++encodeSteinerUnaryResidualGraph rows := by
  rw [augmentOnceInputShape]
  simp only [encodeSteinerUnaryRoundPriorVector,augmentOnceKey,augmentOnceTally,augmentOnceEnd,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.map_replicate,List.map_singleton,List.append_assoc]
  rfl

private theorem augmentOnceFlowSize {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    n+1 ≤ (encodeSteinerUnaryResidualGraph rows).length := by
  unfold encodeSteinerUnaryResidualGraph
  rw [List.length_append]
  change n+1 ≤ (augmentOnceKey n).length+_
  rw [augmentOnceKeyLength]
  exact Nat.le_add_right _ _

private theorem augmentOncePathFits {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) (path : List (Fin n × Fin n)) (found : steinerFlowResidualPath rows source target = some path) :
    let X := (encodeSteinerUnaryAugmentOnce rows source target).length
    (augmentOncePathWord path).length ≤ 2*X*X := by
  dsimp only
  let X := (encodeSteinerUnaryAugmentOnce rows source target).length
  have flowFits : (encodeSteinerUnaryResidualGraph rows).length ≤ X := by
    dsimp only [X]
    rw [augmentOnceInputShape,List.length_append,List.length_append]
    omega
  have vertices : n+1 ≤ X := (augmentOnceFlowSize rows).trans flowFits
  have steps := (augmentOncePathLength rows source target path found).trans vertices
  exact (augmentOncePathWord_length path).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega : n ≤ X)) steps)

/-- The success flag costs one symbol, and each supplied row can grow by one high bit. -/
theorem steinerUnaryAugmentOnceAnswer_length_le {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) :
    (steinerUnaryAugmentOnceAnswer rows source target).length ≤ (encodeSteinerUnaryResidualGraph rows).length+rows.length+1 := by
  rw [steinerUnaryAugmentOnceAnswer_path]
  cases found : steinerFlowResidualPath rows source target with
  | none => simp only [List.length_cons]; omega
  | some path =>
    have fits := steinerUnaryRouteFlowTableAnswer_length_le path rows
    simp only [List.length_cons]
    omega

private theorem augmentOnceEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- Charge the residual search, one table update on the enlarged path frame,
and the copies and return transitions on the original frame. -/
noncomputable def steinerUnaryAugmentOnceTime (size : ℕ) : ℕ :=
  steinerUnaryResidualRouteMachine_polytime.time.eval size+
  steinerUnaryRouteFlowTableMachine_polytime.time.eval (size+2*size*size+1)+
  3*size+2*(2*size*size)+7

/-- A single native run computes the residual path and applies the exact
signed update, or returns the original table with a failure flag. -/
noncomputable def steinerUnaryAugmentOnceMachine_run {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) :
    let input := encodeSteinerUnaryAugmentOnce rows source target
    TM2OutputsInTime steinerUnaryAugmentOnceMachine input (some (steinerUnaryAugmentOnceAnswer rows source target))
      (steinerUnaryAugmentOnceTime input.length) := by
  let Q := encodeSteinerUnaryAugmentOnce rows source target
  let X := Q.length
  let F := encodeSteinerUnaryResidualGraph rows
  let p := steinerUnaryResidualRouteMachine_polytime.time
  let q := steinerUnaryRouteFlowTableMachine_polytime.time
  have prepare : AugmentOnceRun (initList steinerUnaryAugmentOnceMachine Q)
      (augmentOnceCfg (some augmentOnceRouteStart) {input := Q,rawFlow := F.reverse}) (2*X+2) := by
    dsimp only [X]
    rw [show Q = augmentOnceKey target.val++(augmentOnceKey source.val++F) from augmentOnceInputShape rows source target]
    exact augmentOncePrepare target.val source.val F
  have flowFits : F.length ≤ X := by
    change F.length ≤ (encodeSteinerUnaryAugmentOnce rows source target).length
    rw [augmentOnceInputShape,List.length_append,List.length_append]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have route := steinerUnaryResidualRouteMachine_polytime.outputsFun ⟨n,rows,source,target⟩
  change TM2OutputsInTime AugmentOnceRoute (Q.map id)
    (some ((steinerUnaryResidualRouteAnswer rows source target).map id)) (p.eval X) at route
  simp only [List.map_id] at route
  change TM2OutputsInTime steinerUnaryAugmentOnceMachine Q (some (steinerUnaryAugmentOnceAnswer rows source target))
    (steinerUnaryAugmentOnceTime X)
  rw [steinerUnaryAugmentOnceAnswer_path]
  cases found : steinerFlowResidualPath rows source target with
  | none =>
    rw [steinerUnaryResidualRouteAnswer_path,found] at route
    have search := augmentOnceRouteRun F.reverse route
    have inspect := augmentOnceOne (augmentOnceInspect [] {rawFlow := F.reverse})
    have all := augmentOnceThen (augmentOnceThen (augmentOnceThen prepare search) inspect) (augmentOnceFailed F)
    apply augmentOnceWithin all
    change 2*X+2+p.eval X+1+(F.length+1) ≤ p.eval X+q.eval (X+2*X*X+1)+3*X+2*(2*X*X)+7
    omega
  | some path =>
    let P := augmentOncePathWord path
    let U := encodeSteinerUnaryRouteFlowTable path rows
    let output := steinerUnaryRouteFlowTableAnswer path rows
    have pathFits : P.length ≤ 2*X*X := augmentOncePathFits rows source target path found
    have updateFits : U.length ≤ X+2*X*X+1 := by
      change (P++augmentOncePathEnd::F).length ≤ _
      simp only [List.length_append,List.length_cons]
      omega
    have timeFits := augmentOnceEvalMono q updateFits
    change q.eval U.length ≤ q.eval (X+2*X*X+1) at timeFits
    rw [steinerUnaryResidualRouteAnswer_path,found] at route
    have search := augmentOnceRouteRun F.reverse route
    have inspect := augmentOnceOne (augmentOnceInspect (Sum.inl ()::P) {rawFlow := F.reverse})
    have update := steinerUnaryRouteFlowTableMachine_polytime.outputsFun ⟨n,path,rows⟩
    change TM2OutputsInTime AugmentOnceUpdate (U.map id) (some (output.map id)) (q.eval U.length) at update
    simp only [List.map_id] at update
    have all := augmentOnceThen (augmentOnceThen (augmentOnceThen (augmentOnceThen prepare search) inspect)
      (augmentOnceFeed P F)) (augmentOnceUpdateRun update)
    apply augmentOnceWithin all
    change 2*X+2+p.eval X+1+(2*P.length+F.length+3)+(q.eval U.length+1) ≤
      p.eval X+q.eval (X+2*X*X+1)+3*X+2*(2*X*X)+7
    omega

/-- The complete unit step has a uniform native polynomial bound in the
original signed-flow input length. -/
noncomputable def steinerUnaryAugmentOnceMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (BinaryCapacityFlowRow (Fin n × Fin n)) × Fin n × Fin n =>
        encodeSteinerUnaryAugmentOnce input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryAugmentOnceAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryAugmentOnceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryResidualRouteMachine_polytime.time+
    steinerUnaryRouteFlowTableMachine_polytime.time.comp
      (Polynomial.X+Polynomial.C 2*Polynomial.X*Polynomial.X+Polynomial.C 1)+
    Polynomial.C 3*Polynomial.X+Polynomial.C 2*(Polynomial.C 2*Polynomial.X*Polynomial.X)+Polynomial.C 7
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryAugmentOnceTime] using
      steinerUnaryAugmentOnceMachine_run input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
