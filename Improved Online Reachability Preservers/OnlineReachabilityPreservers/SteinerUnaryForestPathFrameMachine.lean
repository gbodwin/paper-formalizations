import OnlineReachabilityPreservers.SteinerStackDrain
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestQueryPriceMachine

/-! Serialize the history rows and final price query for an accepted forest path. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PathFrameSymbol := SteinerForestArcHeaderSymbol
private def pathFrameRejectMark : PathFrameSymbol := Sum.inl ()
private def pathFrameTally : PathFrameSymbol := Sum.inr (some true)
private def pathFrameMark : PathFrameSymbol := Sum.inr (some false)
private def pathFrameUnary (n : ℕ) : List PathFrameSymbol := List.replicate n pathFrameTally

/-- The output contains the framed history and price rows, or a distinct rejection mark. -/
def encodeSteinerUnaryForestArcQueryFrame (frame : Option SteinerForestArcQueryFrame) : List SteinerForestArcHeaderSymbol :=
  match frame with
  | none => [pathFrameRejectMark]
  | some queries =>
    (encodeSteinerUnaryArcRows queries.history ++ some false :: encodeSteinerUnaryArcRows [queries.price]).map Sum.inr

/-- Build the directed history and final price queries from the selected root and path. -/
def steinerUnaryForestPathFrameAnswer (path : Option (Bool × ℕ × List ℕ)) : List SteinerForestArcHeaderSymbol :=
  match path with
  | none => [pathFrameRejectMark]
  | some (outward,root,history) =>
    (steinerUnaryForestQueryPriceAnswer (root,forestHistoryLinkQueries outward root history)).map Sum.inr

private abbrev PathFramePath := steinerUnaryForestPathQueriesMachine
private abbrev PathFramePrice := steinerUnaryForestQueryPriceMachine
private instance : Fintype PathFramePath.Λ := PathFramePath.ΛFin
private instance : Fintype PathFramePath.σ := PathFramePath.σFin
private instance : Fintype PathFramePrice.Λ := PathFramePrice.ΛFin
private instance : Fintype PathFramePrice.σ := PathFramePrice.σFin

private inductive PathFrameLabel where
  | start | readRoot (outward : Bool) | restore (outward : Bool)
  | path (label : PathFramePath.Λ) | attachRoot
  | price (label : PathFramePrice.Λ) | finish | reject
  deriving Fintype

private abbrev PathFrameRegister := Option PathFrameSymbol × PathFramePath.σ × PathFramePrice.σ
private abbrev PathFrameTapes := Fin 9 → List PathFrameSymbol
private abbrev PathFrameCode := StackMachineTag.Program (Fin 9) PathFrameSymbol PathFrameLabel PathFrameRegister

private def pathFrameRecord (seen : Option PathFrameSymbol) : PathFrameRegister :=
  (seen,PathFramePath.initialState,PathFramePrice.initialState)
private def pathFrameInitial : PathFrameRegister := pathFrameRecord none

private def pathFrameGoto (label : PathFrameLabel) : PathFrameCode :=
  load (fun _ => pathFrameInitial) (goto fun _ => label)
private def pathFrameRead (code : PathFrameCode) : PathFrameCode :=
  pop 0 (fun _ => pathFrameRecord) code

private def pathFrameDrain : StackTapeDrain (Fin 9) PathFrameSymbol PathFrameLabel PathFrameRegister where
  ports := List.finRange 9
  complete := List.mem_finRange
  output := 6
  mark := pathFrameRejectMark
  again := .reject
  initial := pathFrameInitial
  record := pathFrameRecord
  read := Prod.fst
  read_record _ := rfl

private def pathFramePathSlots : Fin 6 ↪ Fin 9 where
  toFun slot := slot.castLE (by decide)
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) eq)

private def pathFramePriceSlots : Fin 5 ↪ Fin 9 where
  toFun := ![5,1,2,3,6]
  inj' := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all

private def pathFramePathTag :
    StackMachineTag (Option Bool) PathFrameSymbol PathFramePath.Λ PathFrameLabel PathFramePath.σ PathFrameRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.elim (fun _ => none) some
  writeLabel := .path
  writeRegister register := (none,register,PathFramePrice.initialState)
  readRegister := fun register => register.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def pathFramePriceTag :
    StackMachineTag (Option Bool) PathFrameSymbol PathFramePrice.Λ PathFrameLabel PathFramePrice.σ PathFrameRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.elim (fun _ => none) some
  writeLabel := .price
  writeRegister register := (none,PathFramePath.initialState,register)
  readRegister := fun register => register.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def pathFrameRestore (outward : Bool) : StackPrefixMove (Fin 9) PathFrameSymbol PathFrameLabel PathFrameRegister where
  source := 8
  destination := 0
  apart := by decide
  delimiter := none
  insert := [Sum.inr (some outward)]
  again := .restore outward
  after := some (.path PathFramePath.main)
  initial := pathFrameInitial
  record := pathFrameRecord
  read := Prod.fst
  read_record _ := rfl

private def pathFrameAttach : StackPrefixMove (Fin 9) PathFrameSymbol PathFrameLabel PathFrameRegister where
  source := 7
  destination := 5
  apart := by decide
  delimiter := none
  insert := []
  again := .attachRoot
  after := some (.price PathFramePrice.main)
  initial := pathFrameInitial
  record := pathFrameRecord
  read := Prod.fst
  read_record _ := rfl

private def pathFrameProgram : PathFrameLabel → PathFrameCode
  | .start => pathFrameRead <| branch (fun r => r.1 == some pathFrameTally) (pathFrameGoto (.readRoot true)) <|
      branch (fun r => r.1 == some pathFrameMark) (pathFrameGoto (.readRoot false)) (pathFrameGoto .reject)
  | .readRoot outward => pathFrameRead <| branch (fun r => r.1 == some pathFrameTally)
      (push 7 (fun _ => pathFrameTally) <| push 8 (fun _ => pathFrameTally) (pathFrameGoto (.readRoot outward)))
      (push 0 (fun _ => pathFrameMark) <| push 7 (fun _ => pathFrameMark) (pathFrameGoto (.restore outward)))
  | .restore outward => (pathFrameRestore outward).code
  | .path label => StackIndexEmbedding.statement pathFramePathSlots
      (pathFramePathTag.returningStatement .attachRoot (PathFramePath.m label))
  | .attachRoot => pathFrameAttach.code
  | .price label => StackIndexEmbedding.statement pathFramePriceSlots
      (pathFramePriceTag.returningStatement .finish (PathFramePrice.m label))
  | .finish => load (fun _ => pathFrameInitial) halt
  | .reject => pathFrameDrain.code

/-- Retain the root for the final price framer while running the native history query subroutine. -/
abbrev steinerUnaryForestPathFrameMachine : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 6
  Γ _ := PathFrameSymbol
  Λ := PathFrameLabel
  σ := PathFrameRegister
  m := pathFrameProgram
  main := .start
  initialState := pathFrameInitial

private def pathFrameTapes (input rows output saved work : List PathFrameSymbol) : PathFrameTapes :=
  ![input,[],[],[],[],rows,output,saved,work]

private def pathFrameCfg (label : Option PathFrameLabel) (input rows output saved work : List PathFrameSymbol) :
    steinerUnaryForestPathFrameMachine.Cfg :=
  ⟨label,pathFrameInitial,pathFrameTapes input rows output saved work⟩

private abbrev PathFrameRun (a b : steinerUnaryForestPathFrameMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestPathFrameMachine.step a (some b) time

private def pathFrameOne {a b : steinerUnaryForestPathFrameMachine.Cfg}
    (step : steinerUnaryForestPathFrameMachine.step a = some b) : PathFrameRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def pathFrameThen {a b c : steinerUnaryForestPathFrameMachine.Cfg} {x y : ℕ}
    (first : PathFrameRun a b x) (next : PathFrameRun b c y) : PathFrameRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def pathFrameWithin {a b : steinerUnaryForestPathFrameMachine.Cfg} {x y : ℕ}
    (run : PathFrameRun a b x) (fits : x ≤ y) : PathFrameRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem pathFrameCfg_ext {a b : steinerUnaryForestPathFrameMachine.Cfg}
    (label : a.l = b.l) (register : a.var = b.var) (tapes : ∀ i, a.stk i = b.stk i) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private theorem pathFrameStartStep (outward : Bool) (body : List PathFrameSymbol) :
    steinerUnaryForestPathFrameMachine.step
      (pathFrameCfg (some .start) (Sum.inr (some outward)::body) [] [] [] []) =
      some (pathFrameCfg (some (.readRoot outward)) body [] [] [] []) := by
  cases outward <;> apply congrArg some <;> apply pathFrameCfg_ext <;>
    first | rfl | (intro i; fin_cases i <;> rfl)

private theorem pathFrameRootTallyStep (outward : Bool) (tail saved work : List PathFrameSymbol) :
    steinerUnaryForestPathFrameMachine.step
      (pathFrameCfg (some (.readRoot outward)) (pathFrameTally::tail) [] [] saved work) =
      some (pathFrameCfg (some (.readRoot outward)) tail [] []
        (pathFrameTally::saved) (pathFrameTally::work)) := by
  apply congrArg some
  apply pathFrameCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem pathFrameRootMarkStep (outward : Bool) (tail saved work : List PathFrameSymbol) :
    steinerUnaryForestPathFrameMachine.step
      (pathFrameCfg (some (.readRoot outward)) (pathFrameMark::tail) [] [] saved work) =
      some (pathFrameCfg (some (.restore outward)) (pathFrameMark::tail) [] []
        (pathFrameMark::saved) work) := by
  apply congrArg some
  apply pathFrameCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private def pathFrameReadRoot (outward : Bool) (root seen : ℕ) (tail : List PathFrameSymbol) :
    PathFrameRun (pathFrameCfg (some (.readRoot outward)) (pathFrameUnary root++pathFrameMark::tail)
        [] [] (pathFrameUnary seen) (pathFrameUnary seen))
      (pathFrameCfg (some (.restore outward)) (pathFrameMark::tail) [] []
        (pathFrameMark::pathFrameUnary (seen+root)) (pathFrameUnary (seen+root))) (root+1) := by
  induction root generalizing seen with
  | zero =>
    exact pathFrameOne (pathFrameRootMarkStep outward tail (pathFrameUnary seen) (pathFrameUnary seen))
  | succ root ih =>
    have step := pathFrameOne (pathFrameRootTallyStep outward (pathFrameUnary root++pathFrameMark::tail)
      (pathFrameUnary seen) (pathFrameUnary seen))
    have more := ih (seen+1)
    have count : seen+1+root = seen+(root+1) := by omega
    rw [count] at more
    exact pathFrameWithin (pathFrameThen step more) (by omega)

private def pathFrameOrientedWord (outward : Bool) (root : ℕ) (tail : List PathFrameSymbol) : List PathFrameSymbol :=
  Sum.inr (some outward)::(pathFrameUnary root++pathFrameMark::tail)

private def pathFrameRestoreRun (outward : Bool) (root : ℕ) (tail : List PathFrameSymbol) :
    let archive := pathFrameMark::pathFrameUnary root
    PathFrameRun (pathFrameCfg (some (.restore outward)) (pathFrameMark::tail) [] [] archive (pathFrameUnary root))
      (pathFrameCfg (some (.path PathFramePath.main)) (pathFrameOrientedWord outward root tail) [] [] archive [])
      (root+1) := by
  let tally := pathFrameUnary root
  let archive := pathFrameMark::tally
  let old := pathFrameTapes (pathFrameMark::tail) [] [] archive tally
  let next := pathFrameTapes (pathFrameOrientedWord outward root tail) [] [] archive []
  let part := pathFrameRestore outward
  have moved := part.runAll (host := pathFrameProgram) rfl tally old rfl rfl
  have tape : part.afterTapes tally [] old = next := by
    funext i
    fin_cases i <;> first
    | rfl
    | exact congrArg (fun value => Sum.inr (some outward)::(value++pathFrameMark::tail)) List.reverse_replicate
  have length : tally.length = root := List.length_replicate
  rw [tape,length] at moved
  exact moved

private theorem pathFrameOrientedWord_encode (outward : Bool) (root : ℕ) (history : List ℕ) :
    pathFrameOrientedWord outward root ((encodeSteinerUnaryHistoryLabels history).map Sum.inr) =
      (encodeSteinerUnaryForestPathQueries (outward,root,history)).map Sum.inr := by
  change _ = (some outward::(List.replicate root (some true)++some false::encodeSteinerUnaryHistoryLabels history)).map Sum.inr
  simp only [pathFrameOrientedWord,pathFrameUnary,pathFrameTally,pathFrameMark,List.map_cons,List.map_append,List.map_replicate]

private def pathFramePrepare (outward : Bool) (root : ℕ) (history : List ℕ) :
    let input := (encodeSteinerUnaryForestPathQueries (outward,root,history)).map Sum.inr
    PathFrameRun (pathFrameCfg (some .start) input [] [] [] [])
      (pathFrameCfg (some (.path PathFramePath.main)) input [] [] (pathFrameMark::pathFrameUnary root) []) (2*root+3) := by
  let tail := (encodeSteinerUnaryHistoryLabels history).map (Sum.inr : Option Bool → PathFrameSymbol)
  have start := pathFrameOne (pathFrameStartStep outward (pathFrameUnary root++pathFrameMark::tail))
  have retain := pathFrameReadRoot outward root 0 tail
  rw [Nat.zero_add] at retain
  have restore := pathFrameRestoreRun outward root tail
  have all := pathFrameThen (pathFrameThen start retain) restore
  have form := pathFrameOrientedWord_encode outward root history
  change PathFrameRun (pathFrameCfg (some .start) (pathFrameOrientedWord outward root tail) [] [] [] [])
    (pathFrameCfg (some (.path PathFramePath.main)) (pathFrameOrientedWord outward root tail)
      [] [] (pathFrameMark::pathFrameUnary root) []) _ at all
  rw [form] at all
  exact pathFrameWithin all (by omega)

private noncomputable def pathFrameRejectRun :
    PathFrameRun (pathFrameCfg (some .start) [pathFrameRejectMark] [] [] [] [])
      (pathFrameCfg none [] [] [pathFrameRejectMark] [] []) 2 := by
  have start : steinerUnaryForestPathFrameMachine.step (pathFrameCfg (some .start) [pathFrameRejectMark] [] [] [] []) =
      some (pathFrameCfg (some .reject) [] [] [] [] []) := by
    apply congrArg some
    apply pathFrameCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)
  let empty := pathFrameTapes [] [] [] [] []
  have run := pathFrameDrain.run (host := pathFrameProgram) rfl empty
  have size : StackTapeDrain.mass empty = 0 := by
    simp only [empty,StackTapeDrain.mass,Fin.sum_univ_succ,Fin.sum_univ_zero,pathFrameTapes,
      Matrix.cons_val_zero,Matrix.cons_val_succ,List.length_nil,Nat.zero_add]
  have output : (⟨none,pathFrameInitial,Function.update (fun _ : Fin 9 => ([] : List PathFrameSymbol))
      6 [pathFrameRejectMark]⟩ : steinerUnaryForestPathFrameMachine.Cfg) =
        pathFrameCfg none [] [] [pathFrameRejectMark] [] [] := by
    apply pathFrameCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)
  change EvalsToInTime steinerUnaryForestPathFrameMachine.step _
    (some (⟨none,pathFrameInitial,Function.update (fun _ : Fin 9 => []) 6 [pathFrameRejectMark]⟩ :
      steinerUnaryForestPathFrameMachine.Cfg)) _ at run
  rw [size,output] at run
  exact pathFrameThen (pathFrameOne start) run

private theorem pathFrameInit (input : List PathFrameSymbol) :
    initList steinerUnaryForestPathFrameMachine input = pathFrameCfg (some .start) input [] [] [] [] := by
  apply pathFrameCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem pathFrameDone (answer : List PathFrameSymbol) :
    haltList steinerUnaryForestPathFrameMachine answer = pathFrameCfg none [] [] answer [] [] := by
  apply pathFrameCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private noncomputable def pathFrameRunPath (outward : Bool) (root : ℕ) (history : List ℕ) :
    let input := encodeSteinerUnaryForestPathQueries (outward,root,history)
    let rows := encodeSteinerUnaryArcRows (forestHistoryLinkQueries outward root history)
    let archive := pathFrameMark::pathFrameUnary root
    PathFrameRun (pathFrameCfg (some (.path PathFramePath.main)) (input.map Sum.inr) [] [] archive [])
      (pathFrameCfg (some .attachRoot) [] (rows.map Sum.inr) [] archive []) (7*input.length) := by
  let input := encodeSteinerUnaryForestPathQueries (outward,root,history)
  let rows := encodeSteinerUnaryArcRows (forestHistoryLinkQueries outward root history)
  let archive := pathFrameMark::pathFrameUnary root
  let extra := pathFrameTapes [] [] [] archive []
  have vacant (port : Fin 6) : extra (pathFramePathSlots port) = [] := by fin_cases port <;> rfl
  have enter := StackIndexEmbedding.mountedReturn_mappedSingleton pathFramePathSlots pathFramePathTag .attachRoot extra vacant
    (initList PathFramePath input) 0 input (.path PathFramePath.main) pathFrameInitial rfl rfl (fun _ => rfl)
  have leave := StackIndexEmbedding.mountedReturn_mappedSingleton pathFramePathSlots pathFramePathTag .attachRoot extra vacant
    (haltList PathFramePath rows) 5 rows .attachRoot pathFrameInitial rfl rfl (fun _ => rfl)
  have run : TM2OutputsInTime PathFramePath input (some rows) (7*input.length) :=
    steinerUnaryForestPathQueriesMachine_run (outward,root,history)
  have stage := StackIndexEmbedding.mountedReturn_run pathFramePathSlots pathFramePathTag .attachRoot extra
    (base := PathFramePath.m) (host := pathFrameProgram) (fun _ => rfl) run
  rw [enter,leave] at stage
  have first : Function.update extra (pathFramePathSlots 0) (input.map pathFramePathTag.writeSymbol) =
      pathFrameTapes (input.map Sum.inr) [] [] archive [] := by
    funext i
    fin_cases i <;> rfl
  have last : Function.update extra (pathFramePathSlots 5) (rows.map pathFramePathTag.writeSymbol) =
      pathFrameTapes [] (rows.map Sum.inr) [] archive [] := by
    funext i
    fin_cases i <;> rfl
  rw [first,last] at stage
  exact stage

private def pathFrameRunAttach (root : ℕ) (rows : List (ℕ × ℕ)) :
    let data := (encodeSteinerUnaryArcRows rows).map Sum.inr
    let archive := pathFrameMark::pathFrameUnary root
    PathFrameRun (pathFrameCfg (some .attachRoot) [] data [] archive [])
      (pathFrameCfg (some (.price PathFramePrice.main)) []
        ((encodeSteinerUnaryForestQueryPrice (root,rows)).map Sum.inr) [] [] []) (root+2) := by
  let data := (encodeSteinerUnaryArcRows rows).map (Sum.inr : Option Bool → PathFrameSymbol)
  let archive := pathFrameMark::pathFrameUnary root
  let before := pathFrameTapes [] data [] archive []
  let combined := (encodeSteinerUnaryForestQueryPrice (root,rows)).map (Sum.inr : Option Bool → PathFrameSymbol)
  let after := pathFrameTapes [] combined [] [] []
  have moved := pathFrameAttach.runAll (host := pathFrameProgram) rfl archive before rfl rfl
  have reversed : archive.reverse++data = combined := by
    have form : combined = pathFrameUnary root++pathFrameMark::data := by
      change ((List.replicate root (some true)++some false::encodeSteinerUnaryArcRows rows).map Sum.inr) = _
      simp only [pathFrameUnary,pathFrameTally,pathFrameMark,data,List.map_append,List.map_cons,List.map_replicate]
    rw [form]
    simp only [archive,List.reverse_cons,pathFrameUnary,List.reverse_replicate,List.append_assoc,List.singleton_append]
  have tape : pathFrameAttach.afterTapes archive [] before = after := by
    funext i
    fin_cases i <;> first | rfl | exact reversed
  have length : archive.length = root+1 := by simp only [archive,List.length_cons,pathFrameUnary,List.length_replicate]
  rw [tape,length] at moved
  exact moved

private noncomputable def pathFrameRunPrice (root : ℕ) (rows : List (ℕ × ℕ)) :
    let input := encodeSteinerUnaryForestQueryPrice (root,rows)
    let complete := steinerUnaryForestQueryPriceAnswer (root,rows)
    PathFrameRun (pathFrameCfg (some (.price PathFramePrice.main)) [] (input.map Sum.inr) [] [] [])
      (pathFrameCfg (some .finish) [] [] (complete.map Sum.inr) [] []) (4*input.length+3) := by
  let input := encodeSteinerUnaryForestQueryPrice (root,rows)
  let complete := steinerUnaryForestQueryPriceAnswer (root,rows)
  let extra := pathFrameTapes [] [] [] [] []
  have vacant (port : Fin 5) : extra (pathFramePriceSlots port) = [] := by fin_cases port <;> rfl
  have enter := StackIndexEmbedding.mountedReturn_mappedSingleton pathFramePriceSlots pathFramePriceTag .finish extra vacant
    (initList PathFramePrice input) 0 input (.price PathFramePrice.main) pathFrameInitial rfl rfl (fun _ => rfl)
  have leave := StackIndexEmbedding.mountedReturn_mappedSingleton pathFramePriceSlots pathFramePriceTag .finish extra vacant
    (haltList PathFramePrice complete) 4 complete .finish pathFrameInitial rfl rfl (fun _ => rfl)
  have run : TM2OutputsInTime PathFramePrice input (some complete) (4*input.length+3) :=
    steinerUnaryForestQueryPriceMachine_run (root,rows)
  have stage := StackIndexEmbedding.mountedReturn_run pathFramePriceSlots pathFramePriceTag .finish extra
    (base := PathFramePrice.m) (host := pathFrameProgram) (fun _ => rfl) run
  rw [enter,leave] at stage
  have first : Function.update extra (pathFramePriceSlots 0) (input.map pathFramePriceTag.writeSymbol) =
      pathFrameTapes [] (input.map Sum.inr) [] [] [] := by
    funext i
    fin_cases i <;> rfl
  have last : Function.update extra (pathFramePriceSlots 4) (complete.map pathFramePriceTag.writeSymbol) =
      pathFrameTapes [] [] (complete.map Sum.inr) [] [] := by
    funext i
    fin_cases i <;> rfl
  rw [first,last] at stage
  exact stage

private def pathFrameFinishRun (answer : List PathFrameSymbol) :
    PathFrameRun (pathFrameCfg (some .finish) [] [] answer [] []) (pathFrameCfg none [] [] answer [] []) 1 :=
  pathFrameOne rfl

private theorem pathFramePathLength (outward : Bool) (root : ℕ) (history : List ℕ) :
    (encodeSteinerUnaryForestPathQueries (outward,root,history)).length =
      root+(encodeSteinerUnaryHistoryLabels history).length+2 := by
  change (some outward::(List.replicate root (some true)++some false::encodeSteinerUnaryHistoryLabels history)).length = _
  simp only [List.length_cons,List.length_append,List.length_replicate]
  omega

private theorem pathFramePriceLength (root : ℕ) (rows : List (ℕ × ℕ)) :
    (encodeSteinerUnaryForestQueryPrice (root,rows)).length = root+(encodeSteinerUnaryArcRows rows).length+1 := by
  change (List.replicate root (some true)++some false::encodeSteinerUnaryArcRows rows).length = _
  simp only [List.length_cons,List.length_append,List.length_replicate]
  omega

/-- The combined history and final query frame is at most linear in the original path frame. -/
theorem steinerUnaryForestPathFrameAnswer_length_le (path : Option (Bool × ℕ × List ℕ)) :
    (steinerUnaryForestPathFrameAnswer path).length ≤ 6*(encodeSteinerUnaryForestArcPath path).length+1 := by
  cases path with
  | none => decide
  | some value =>
    rcases value with ⟨outward,root,history⟩
    let input := encodeSteinerUnaryForestPathQueries (outward,root,history)
    let rows := forestHistoryLinkQueries outward root history
    have rootSize := pathFramePathLength outward root history
    have rowsSize : (encodeSteinerUnaryArcRows rows).length ≤ 2*input.length :=
      steinerUnaryForestPathQueriesAnswer_length_le (outward,root,history)
    have fit := steinerUnaryForestQueryPriceAnswer_length_le (root,rows)
    change ((steinerUnaryForestQueryPriceAnswer (root,rows)).map (Sum.inr : Option Bool → PathFrameSymbol)).length ≤
      6*(input.map Sum.inr).length+1
    rw [List.length_map,List.length_map]
    rw [pathFramePriceLength] at fit
    change input.length = root+(encodeSteinerUnaryHistoryLabels history).length+2 at rootSize
    omega

/-- The native pipeline produces all endpoint rows and the exact final price pair in linear time. -/
noncomputable def steinerUnaryForestPathFrameMachine_run (path : Option (Bool × ℕ × List ℕ)) :
    let input := encodeSteinerUnaryForestArcPath path
    TM2OutputsInTime steinerUnaryForestPathFrameMachine input (some (steinerUnaryForestPathFrameAnswer path))
      (22*input.length+15) := by
  change PathFrameRun (initList _ _) (haltList _ _) _
  rw [pathFrameInit,pathFrameDone]
  cases path with
  | none => exact pathFrameWithin pathFrameRejectRun (by decide)
  | some value =>
    rcases value with ⟨outward,root,history⟩
    let input := encodeSteinerUnaryForestPathQueries (outward,root,history)
    let rows := forestHistoryLinkQueries outward root history
    have prepare := pathFramePrepare outward root history
    have collect := pathFrameRunPath outward root history
    have attach := pathFrameRunAttach root rows
    have finalize := pathFrameRunPrice root rows
    have finish := pathFrameFinishRun ((steinerUnaryForestQueryPriceAnswer (root,rows)).map Sum.inr)
    have all := pathFrameThen (pathFrameThen (pathFrameThen (pathFrameThen prepare collect) attach) finalize) finish
    have rootSize : input.length = root+(encodeSteinerUnaryHistoryLabels history).length+2 :=
      pathFramePathLength outward root history
    have rowsSize : (encodeSteinerUnaryArcRows rows).length ≤ 2*input.length :=
      steinerUnaryForestPathQueriesAnswer_length_le (outward,root,history)
    change PathFrameRun (pathFrameCfg (some .start) (input.map Sum.inr) [] [] [] [])
      (pathFrameCfg none [] [] ((steinerUnaryForestQueryPriceAnswer (root,rows)).map Sum.inr) [] [])
      (22*(input.map (Sum.inr : Option Bool → PathFrameSymbol)).length+15)
    rw [List.length_map]
    apply pathFrameWithin all
    change 2*root+3+7*input.length+(root+2)+(4*(encodeSteinerUnaryForestQueryPrice (root,rows)).length+3)+1 ≤
      22*input.length+15
    rw [pathFramePriceLength]
    omega

/-- The native output specification agrees with the exact forest query frame, including rejection. -/
theorem steinerUnaryForestPathFrameAnswer_fields (left right : SteinerForestRankFields) :
    steinerUnaryForestPathFrameAnswer (steinerForestFieldsArcPath left right) =
      encodeSteinerUnaryForestArcQueryFrame (steinerForestFieldsArcQueryFrame left right) := by
  rw [← steinerForestFieldsArcPath_queryFrame left right]
  cases steinerForestFieldsArcPath left right with
  | none => rfl
  | some path =>
    rcases path with ⟨outward,root,history⟩
    rfl

/-- The selected path from a decoded vertex pair produces the exact original lookup rows. -/
noncomputable def steinerUnaryForestPathFrameMachine_run_fields (left right : SteinerForestRankFields) :
    let input := encodeSteinerUnaryForestArcPath (steinerForestFieldsArcPath left right)
    TM2OutputsInTime steinerUnaryForestPathFrameMachine input
      (some (encodeSteinerUnaryForestArcQueryFrame (steinerForestFieldsArcQueryFrame left right)))
      (22*input.length+15) := by
  rw [← steinerUnaryForestPathFrameAnswer_fields]
  exact steinerUnaryForestPathFrameMachine_run (steinerForestFieldsArcPath left right)

/-- Endpoint generation has a uniform linear native transition certificate. -/
noncomputable def steinerUnaryForestPathFrameMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestArcPath id steinerUnaryForestPathFrameAnswer where
  tm := steinerUnaryForestPathFrameMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 22*Polynomial.X+Polynomial.C 15
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryForestPathFrameMachine_run input

end OnlineReachabilityPreservers
