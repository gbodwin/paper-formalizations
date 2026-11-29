import OnlineReachabilityPreservers.SteinerForestMetricQueries
import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryArcQueryMachine
import OnlineReachabilityPreservers.SteinerUnaryForestHistoryUnrankMachine

/-! Serialize the directed original-graph queries of a selected forest history. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PathQuerySymbol := Option Bool
private def pathQueryTally : PathQuerySymbol := some true
private def pathQueryMark : PathQuerySymbol := some false
private def pathQueryUnary (value : ℕ) : List PathQuerySymbol := List.replicate value pathQueryTally

/-- One orientation bit precedes the unary root and its ordered history. -/
def encodeSteinerUnaryForestPathQueries (input : Bool × ℕ × List ℕ) : List (Option Bool) :=
  some input.1 :: encodeSteinerUnaryHistoryLabels (input.2.1::input.2.2)

/-- Serialize every consecutive pair in the direction used by the metric forest. -/
def steinerUnaryForestPathQueriesAnswer (input : Bool × ℕ × List ℕ) : List (Option Bool) :=
  encodeSteinerUnaryArcRows (forestHistoryLinkQueries input.1 input.2.1 input.2.2)

private inductive PathQueryLabel where
  | direction | root (outward : Bool) | next (outward : Bool) | collect (outward : Bool)
  | first (outward : Bool) | second (outward : Bool) | retain (outward : Bool)
  | clear | output
  deriving Fintype

private abbrev PathQueryRegister := Option PathQuerySymbol
private abbrev PathQueryCode := StackMachineTag.Program (Fin 6) PathQuerySymbol PathQueryLabel PathQueryRegister
private abbrev PathQueryTapes := Fin 6 → List PathQuerySymbol

private def pathQueryGoto (label : PathQueryLabel) : PathQueryCode :=
  load (fun _ => none) (goto fun _ => label)
private def pathQueryRead (slot : Fin 6) (rest : PathQueryCode) : PathQueryCode := pop slot (fun _ seen => seen) rest

private inductive PathQueryMove where
  | root (outward : Bool) | first (outward : Bool) | second (outward : Bool) | retain (outward : Bool) | output

private def pathQuerySource : PathQueryMove → Fin 6
  | .root _ => 0
  | .first outward => if outward then 1 else 2
  | .second outward => if outward then 2 else 1
  | .retain _ => 3
  | .output => 4

private def pathQueryDest : PathQueryMove → Fin 6
  | .root _ | .retain _ => 1
  | .first _ | .second _ => 4
  | .output => 5

private def pathQueryStop : PathQueryMove → Option PathQuerySymbol
  | .root _ => some pathQueryMark
  | _ => none

private def pathQueryInsert : PathQueryMove → List PathQuerySymbol
  | .first _ | .second _ => [none]
  | _ => []

private def pathQueryFrom : PathQueryMove → PathQueryLabel
  | .root outward => .root outward
  | .first outward => .first outward
  | .second outward => .second outward
  | .retain outward => .retain outward
  | .output => .output

private def pathQueryAfter : PathQueryMove → Option PathQueryLabel
  | .root outward | .retain outward => some (.next outward)
  | .first outward => some (.second outward)
  | .second outward => some (.retain outward)
  | .output => none

private def pathQueryMove (phase : PathQueryMove) : StackPrefixMove (Fin 6) PathQuerySymbol PathQueryLabel PathQueryRegister where
  source := pathQuerySource phase
  destination := pathQueryDest phase
  apart := by
    cases phase with
    | root outward | first outward | second outward | retain outward => cases outward <;> decide
    | output => decide
  delimiter := pathQueryStop phase
  insert := pathQueryInsert phase
  again := pathQueryFrom phase
  after := pathQueryAfter phase
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def pathQueryProgram : PathQueryLabel → PathQueryCode
  | .direction => pathQueryRead 0 <| branch (fun seen => seen == some pathQueryTally)
      (pathQueryGoto (.root true)) (pathQueryGoto (.root false))
  | .root outward => (pathQueryMove (.root outward)).code
  | .first outward => (pathQueryMove (.first outward)).code
  | .second outward => (pathQueryMove (.second outward)).code
  | .retain outward => (pathQueryMove (.retain outward)).code
  | .output => (pathQueryMove .output).code
  | .next outward =>
    peek 0 (fun _ seen => seen) <| branch Option.isSome (pathQueryGoto (.collect outward)) (pathQueryGoto .clear)
  | .collect outward =>
    pathQueryRead 0 <| branch (fun seen => seen == some pathQueryTally)
      (push 2 (fun _ => pathQueryTally) <| push 3 (fun _ => pathQueryTally) (pathQueryGoto (.collect outward)))
      (pathQueryGoto (.first outward))
  | .clear => pathQueryRead 1 <| branch Option.isSome (pathQueryGoto .clear) (pathQueryGoto .output)

/-- Form the directed query rows natively while retaining just the latest original label. -/
abbrev steinerUnaryForestPathQueriesMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 5
  Γ _ := PathQuerySymbol
  Λ := PathQueryLabel
  σ := PathQueryRegister
  m := pathQueryProgram
  main := .direction
  initialState := none

private def pathQueryTapes (raw parent current saved archive answer : List PathQuerySymbol) : PathQueryTapes :=
  ![raw,parent,current,saved,archive,answer]

private def pathQueryCfg (label : Option PathQueryLabel) (raw parent current saved archive answer : List PathQuerySymbol) :
    steinerUnaryForestPathQueriesMachine.Cfg := ⟨label,none,pathQueryTapes raw parent current saved archive answer⟩

private abbrev PathQueryRun (a b : steinerUnaryForestPathQueriesMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestPathQueriesMachine.step a (some b) clock

private def pathQueryOne {a b : steinerUnaryForestPathQueriesMachine.Cfg}
    (step : steinerUnaryForestPathQueriesMachine.step a = some b) : PathQueryRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def pathQueryThen {a b c : steinerUnaryForestPathQueriesMachine.Cfg} {x y : ℕ}
    (first : PathQueryRun a b x) (next : PathQueryRun b c y) : PathQueryRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def pathQueryWithin {a b : steinerUnaryForestPathQueriesMachine.Cfg} {x y : ℕ}
    (run : PathQueryRun a b x) (fits : x ≤ y) : PathQueryRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem pathQueryCfg_eq {c : steinerUnaryForestPathQueriesMachine.Cfg} {state : Option PathQueryLabel}
    {raw parent current saved archive answer : List PathQuerySymbol}
    (label : c.l = state) (register : c.var = none)
    (s0 : c.stk 0 = raw) (s1 : c.stk 1 = parent) (s2 : c.stk 2 = current)
    (s3 : c.stk 3 = saved) (s4 : c.stk 4 = archive) (s5 : c.stk 5 = answer) :
    c = pathQueryCfg state raw parent current saved archive answer := by
  rcases c with ⟨old,seen,tapes⟩
  cases label
  cases register
  apply congrArg (fun word => (⟨old,none,word⟩ : steinerUnaryForestPathQueriesMachine.Cfg))
  funext slot
  fin_cases slot <;> first | exact s0 | exact s1 | exact s2 | exact s3 | exact s4 | exact s5

private abbrev pathQueryExecuted (label : PathQueryLabel) (raw parent current saved archive answer : List PathQuerySymbol) :
    steinerUnaryForestPathQueriesMachine.Cfg :=
  TM2.stepAux (pathQueryProgram label) none (pathQueryTapes raw parent current saved archive answer)

private theorem pathQueryStep {label : PathQueryLabel} {state : Option PathQueryLabel}
    {raw parent current saved archive answer raw' parent' current' saved' archive' answer' : List PathQuerySymbol}
    (next : (pathQueryExecuted label raw parent current saved archive answer).l = state)
    (register : (pathQueryExecuted label raw parent current saved archive answer).var = none)
    (s0 : (pathQueryExecuted label raw parent current saved archive answer).stk 0 = raw')
    (s1 : (pathQueryExecuted label raw parent current saved archive answer).stk 1 = parent')
    (s2 : (pathQueryExecuted label raw parent current saved archive answer).stk 2 = current')
    (s3 : (pathQueryExecuted label raw parent current saved archive answer).stk 3 = saved')
    (s4 : (pathQueryExecuted label raw parent current saved archive answer).stk 4 = archive')
    (s5 : (pathQueryExecuted label raw parent current saved archive answer).stk 5 = answer') :
    steinerUnaryForestPathQueriesMachine.step (pathQueryCfg (some label) raw parent current saved archive answer) =
      some (pathQueryCfg state raw' parent' current' saved' archive' answer') :=
  congrArg some (pathQueryCfg_eq next register s0 s1 s2 s3 s4 s5)

private theorem pathQueryDirectionStep (outward : Bool) (word : List PathQuerySymbol) :
    steinerUnaryForestPathQueriesMachine.step (pathQueryCfg (some .direction) (some outward::word) [] [] [] [] []) =
      some (pathQueryCfg (some (.root outward)) word [] [] [] [] []) := by
  cases outward <;> apply pathQueryStep <;> rfl

private theorem pathQueryNextStep (outward : Bool) (word parent archive : List PathQuerySymbol) :
    steinerUnaryForestPathQueriesMachine.step (pathQueryCfg (some (.next outward)) word parent [] [] archive []) =
      some (pathQueryCfg (some (if word.isEmpty then .clear else .collect outward)) word parent [] [] archive []) := by
  cases word <;> apply pathQueryStep <;> rfl

private theorem pathQueryCollectStep (outward : Bool) (word parent current saved archive : List PathQuerySymbol) :
    steinerUnaryForestPathQueriesMachine.step (pathQueryCfg (some (.collect outward))
      (pathQueryTally::word) parent current saved archive []) =
      some (pathQueryCfg (some (.collect outward)) word parent (pathQueryTally::current) (pathQueryTally::saved) archive []) := by
  apply pathQueryStep <;> rfl

private theorem pathQueryCollectEnd (outward : Bool) (word parent current saved archive : List PathQuerySymbol) :
    steinerUnaryForestPathQueriesMachine.step (pathQueryCfg (some (.collect outward))
      (pathQueryMark::word) parent current saved archive []) =
      some (pathQueryCfg (some (.first outward)) word parent current saved archive []) := by
  apply pathQueryStep <;> rfl

private theorem pathQueryClearStep (parent archive : List PathQuerySymbol) :
    steinerUnaryForestPathQueriesMachine.step (pathQueryCfg (some .clear) [] parent [] [] archive []) =
      some (pathQueryCfg (some (if parent.isEmpty then .output else .clear)) [] parent.tail [] [] archive []) := by
  cases parent <;> apply pathQueryStep <;> rfl

private def pathQueryCollect (outward : Bool) (value seen : ℕ) (word parent archive : List PathQuerySymbol) :
    PathQueryRun (pathQueryCfg (some (.collect outward)) (pathQueryUnary value++pathQueryMark::word) parent
        (pathQueryUnary seen) (pathQueryUnary seen) archive [])
      (pathQueryCfg (some (.first outward)) word parent (pathQueryUnary (seen+value)) (pathQueryUnary (seen+value)) archive [])
      (value+1) := by
  induction value generalizing seen with
  | zero =>
    simpa only [pathQueryUnary,List.replicate_zero,List.nil_append,Nat.add_zero,Nat.zero_add] using
      pathQueryOne (pathQueryCollectEnd outward word parent (pathQueryUnary seen) (pathQueryUnary seen) archive)
  | succ value ih =>
    have keep := pathQueryOne (pathQueryCollectStep outward (pathQueryUnary value++pathQueryMark::word)
      parent (pathQueryUnary seen) (pathQueryUnary seen) archive)
    have next := ih (seen+1)
    have count : seen+1+value = seen+(value+1) := by omega
    rw [count] at next
    simpa only [pathQueryUnary,List.replicate_succ,List.cons_append,Nat.add_comm] using pathQueryThen keep next

private def pathQueryClear (parent archive : List PathQuerySymbol) :
    PathQueryRun (pathQueryCfg (some .clear) [] parent [] [] archive [])
      (pathQueryCfg (some .output) [] [] [] [] archive []) (parent.length+1) := by
  induction parent with
  | nil => exact pathQueryOne (pathQueryClearStep [] archive)
  | cons value parent ih =>
    have step := pathQueryOne (pathQueryClearStep (value::parent) archive)
    simpa only [List.isEmpty_cons,Bool.false_eq_true,ite_false,List.tail_cons,List.length_cons,Nat.add_comm] using
      pathQueryThen step ih

private theorem pathQueryMoveCode (mode : PathQueryMove) :
    pathQueryProgram (pathQueryMove mode).again = (pathQueryMove mode).code := by cases mode <;> rfl

private def pathQueryTransfer (mode : PathQueryMove) (count : ℕ) (tail : List PathQuerySymbol)
    (tapes assembled : PathQueryTapes)
    (shape : tapes (pathQuerySource mode) = pathQueryUnary count++tail)
    (allowed : (pathQueryMove mode).accept (some pathQueryTally) = true)
    (stop : (pathQueryMove mode).accept tail.head? = false)
    (arrange : Function.update (Function.update tapes (pathQueryDest mode)
      (pathQueryInsert mode++pathQueryUnary count++tapes (pathQueryDest mode))) (pathQuerySource mode) tail.tail = assembled) :
    PathQueryRun ⟨some (pathQueryFrom mode),none,tapes⟩ ⟨pathQueryAfter mode,none,assembled⟩ (count+1) := by
  have run := (pathQueryMove mode).runUnary (pathQueryMoveCode mode) pathQueryTally count tail tapes shape allowed stop
  rw [StackPrefixMove.afterTapes,List.reverse_replicate] at run
  change EvalsToInTime (TM2.step pathQueryProgram) ⟨some (pathQueryFrom mode),none,tapes⟩
    (some ⟨pathQueryAfter mode,none,Function.update (Function.update tapes (pathQueryDest mode)
      (pathQueryInsert mode++pathQueryUnary count++tapes (pathQueryDest mode))) (pathQuerySource mode) tail.tail⟩) _ at run
  rw [arrange] at run
  exact run

private theorem pathQueryLabelWord (label : ℕ) (rest : List ℕ) :
    encodeSteinerUnaryHistoryLabels (label::rest) =
      pathQueryUnary label++pathQueryMark::encodeSteinerUnaryHistoryLabels rest := rfl

private theorem pathQueryLabelLength (label : ℕ) (rest : List ℕ) :
    (encodeSteinerUnaryHistoryLabels (label::rest)).length = label+(encodeSteinerUnaryHistoryLabels rest).length+1 := by
  rw [pathQueryLabelWord]
  simp only [pathQueryUnary,List.length_append,List.length_cons,List.length_replicate]
  omega
/-- Reverse a unary arc row in front of a preserved suffix. -/
theorem encodeSteinerUnaryArcRow_reverse_append (source target : ℕ) (archive : List (Option Bool)) :
    (encodeSteinerUnaryArcRows [(source,target)]).reverse++archive =
      none :: (List.replicate target (some true) ++ none :: (List.replicate source (some true) ++ archive)) := by
  rw [encodeSteinerUnaryArcRows_cons]
  change (pathQueryUnary source ++ none :: (pathQueryUnary target ++ [none])).reverse ++ archive = _
  simp only [pathQueryUnary,pathQueryTally,List.reverse_append,List.reverse_cons,List.reverse_nil,List.reverse_replicate,
    List.append_assoc,List.cons_append,List.nil_append]

private def pathQueryRow (outward : Bool) (u v : ℕ) (raw archive : List PathQuerySymbol) :
    let edge := if outward then (u,v) else (v,u)
    PathQueryRun (pathQueryCfg (some (.first outward)) raw (pathQueryUnary u) (pathQueryUnary v) (pathQueryUnary v) archive [])
      (pathQueryCfg (some (.retain outward)) raw [] [] (pathQueryUnary v)
        ((encodeSteinerUnaryArcRows [edge]).reverse++archive) []) (u+v+2) := by
  let edge := if outward then (u,v) else (v,u)
  let parent := if outward then [] else pathQueryUnary u
  let current := if outward then pathQueryUnary v else []
  let before := pathQueryTapes raw (pathQueryUnary u) (pathQueryUnary v) (pathQueryUnary v) archive []
  let midway := pathQueryTapes raw parent current (pathQueryUnary v) (none :: (pathQueryUnary edge.1 ++ archive)) []
  let after := pathQueryTapes raw [] [] (pathQueryUnary v) ((encodeSteinerUnaryArcRows [edge]).reverse++archive) []
  have feedFirst : PathQueryRun ⟨some (.first outward),none,before⟩ ⟨some (.second outward),none,midway⟩ (edge.1+1) := by
    refine pathQueryTransfer (.first outward) edge.1 [] before midway ?_ rfl rfl ?_
    · cases outward <;> exact (List.append_nil _).symm
    · cases outward <;> funext i <;> fin_cases i <;> rfl
  have feedSecond : PathQueryRun ⟨some (.second outward),none,midway⟩ ⟨some (.retain outward),none,after⟩ (edge.2+1) := by
    refine pathQueryTransfer (.second outward) edge.2 [] midway after ?_ rfl rfl ?_
    · cases outward <;> exact (List.append_nil _).symm
    · cases outward <;> funext i <;> fin_cases i <;> first | rfl | exact (encodeSteinerUnaryArcRow_reverse_append _ _ _).symm
  have both := pathQueryThen feedFirst feedSecond
  exact pathQueryWithin both (by cases outward <;> simp [edge] <;> omega)

private def pathQueryBegin (outward : Bool) (root : ℕ) (labels : List ℕ) :
    let word := encodeSteinerUnaryForestPathQueries (outward,root,labels)
    let raw := encodeSteinerUnaryHistoryLabels labels
    PathQueryRun (pathQueryCfg (some .direction) word [] [] [] [] [])
      (pathQueryCfg (some (.next outward)) raw (pathQueryUnary root) [] [] [] []) (root+2) := by
  let raw := encodeSteinerUnaryHistoryLabels labels
  let word := pathQueryUnary root ++ pathQueryMark :: raw
  let before := pathQueryTapes word [] [] [] [] []
  let after := pathQueryTapes raw (pathQueryUnary root) [] [] [] []
  have direction := pathQueryOne (pathQueryDirectionStep outward word)
  have rootRun : PathQueryRun (pathQueryCfg (some (.root outward)) word [] [] [] [] [])
      (pathQueryCfg (some (.next outward)) raw (pathQueryUnary root) [] [] [] []) (root+1) := by
    refine pathQueryTransfer (.root outward) root (pathQueryMark::raw) before after rfl rfl rfl ?_
    funext slot
    fin_cases slot <;> first | rfl | exact List.append_nil _
  exact pathQueryWithin (pathQueryThen direction rootRun) (by omega)

private def pathQueryRound (outward : Bool) (u v : ℕ) (raw archive : List PathQuerySymbol) :
    let edge := if outward then (u,v) else (v,u)
    PathQueryRun (pathQueryCfg (some (.next outward)) (pathQueryUnary v ++ pathQueryMark :: raw)
        (pathQueryUnary u) [] [] archive [])
      (pathQueryCfg (some (.next outward)) raw (pathQueryUnary v) [] []
        ((encodeSteinerUnaryArcRows [edge]).reverse++archive) []) (u+3*v+5) := by
  let edge := if outward then (u,v) else (v,u)
  let word := pathQueryUnary v ++ pathQueryMark :: raw
  let archived := (encodeSteinerUnaryArcRows [edge]).reverse++archive
  have hasRecord : word.isEmpty = false := by cases v <;> rfl
  have peek := pathQueryOne (pathQueryNextStep outward word (pathQueryUnary u) archive)
  simp only [hasRecord,Bool.false_eq_true,ite_false] at peek
  have collect := pathQueryCollect outward v 0 raw (pathQueryUnary u) archive
  simp only [Nat.zero_add] at collect
  have row := pathQueryRow outward u v raw archive
  let before := pathQueryTapes raw [] [] (pathQueryUnary v) archived []
  let after := pathQueryTapes raw (pathQueryUnary v) [] [] archived []
  have retain : PathQueryRun (pathQueryCfg (some (.retain outward)) raw [] [] (pathQueryUnary v) archived [])
      (pathQueryCfg (some (.next outward)) raw (pathQueryUnary v) [] [] archived []) (v+1) := by
    refine pathQueryTransfer (.retain outward) v [] before after ((List.append_nil _).symm) rfl rfl ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  exact pathQueryWithin (pathQueryThen (pathQueryThen (pathQueryThen peek collect) row) retain) (by omega)

private def pathQueryEmit (word : List PathQuerySymbol) :
    PathQueryRun (pathQueryCfg (some .output) [] [] [] [] word.reverse [])
      (pathQueryCfg none [] [] [] [] [] word) (word.length+1) := by
  let part := pathQueryMove .output
  let before := pathQueryTapes [] [] [] [] word.reverse []
  let after := pathQueryTapes [] [] [] [] [] word
  have run := part.runAll (host := pathQueryProgram) rfl word.reverse before rfl rfl
  have assembled : part.afterTapes word.reverse [] before = after := by
    funext slot
    fin_cases slot <;> first | rfl | exact (List.append_nil _).trans (List.reverse_reverse _)
  rw [assembled,List.length_reverse] at run
  exact run

private theorem pathQueryRowLength (source target : ℕ) (rows : List (ℕ × ℕ)) :
    (encodeSteinerUnaryArcRows ((source,target)::rows)).length =
      source+target+2+(encodeSteinerUnaryArcRows rows).length := by
  rw [encodeSteinerUnaryArcRows_cons]
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem pathQueryOutputLength (outward : Bool) (root : ℕ) (labels : List ℕ) :
    (encodeSteinerUnaryArcRows (forestHistoryLinkQueries outward root labels)).length ≤
      root+2*(encodeSteinerUnaryHistoryLabels labels).length := by
  induction labels generalizing root with
  | nil =>
    change 0 ≤ root+2*0
    exact Nat.zero_le _
  | cons label labels ih =>
    rw [pathQueryLabelLength]
    have later := ih label
    have word (source target : ℕ) :
        (encodeSteinerUnaryArcRows ((source,target)::forestHistoryLinkQueries outward label labels)).length =
          source+target+2+(encodeSteinerUnaryArcRows (forestHistoryLinkQueries outward label labels)).length :=
      pathQueryRowLength source target _
    cases outward
    · change (encodeSteinerUnaryArcRows ((label,root)::forestHistoryLinkQueries false label labels)).length ≤ _
      rw [word]
      omega
    · change (encodeSteinerUnaryArcRows ((root,label)::forestHistoryLinkQueries true label labels)).length ≤ _
      rw [word]
      omega

private def pathQueryLoop (outward : Bool) (root : ℕ) (labels : List ℕ) (archive : List PathQuerySymbol) :
    let raw := encodeSteinerUnaryHistoryLabels labels
    let output := encodeSteinerUnaryArcRows (forestHistoryLinkQueries outward root labels)
    PathQueryRun (pathQueryCfg (some (.next outward)) raw (pathQueryUnary root) [] [] archive [])
      (pathQueryCfg (some .output) [] [] [] [] (output.reverse++archive) []) (root+5*raw.length+2) := by
  induction labels generalizing root archive with
  | nil =>
    have next := pathQueryOne (pathQueryNextStep outward [] (pathQueryUnary root) archive)
    have clear := pathQueryClear (pathQueryUnary root) archive
    apply pathQueryWithin (pathQueryThen next clear)
    change 1+((pathQueryUnary root).length+1) ≤ root+5*0+2
    simp only [pathQueryUnary,List.length_replicate]
    omega
  | cons label labels ih =>
    let raw := encodeSteinerUnaryHistoryLabels labels
    let edge := if outward then (root,label) else (label,root)
    let saved := (encodeSteinerUnaryArcRows [edge]).reverse++archive
    let tail := encodeSteinerUnaryArcRows (forestHistoryLinkQueries outward label labels)
    let output := encodeSteinerUnaryArcRows (forestHistoryLinkQueries outward root (label::labels))
    have round := pathQueryRound outward root label raw archive
    have next := ih label saved
    have rows : output = encodeSteinerUnaryArcRows [edge]++tail := by
      cases outward <;> exact encodeSteinerUnaryArcRows_append [(_,_)] _
    have order : tail.reverse++saved = output.reverse++archive := by
      rw [rows,List.reverse_append,List.append_assoc]
    change PathQueryRun (pathQueryCfg (some (.next outward)) raw (pathQueryUnary label) [] [] saved [])
      (pathQueryCfg (some .output) [] [] [] [] (tail.reverse++saved) []) (label+5*raw.length+2) at next
    rw [order] at next
    apply pathQueryWithin (pathQueryThen round next)
    rw [pathQueryLabelLength]
    change root+3*label+5+(label+5*raw.length+2) ≤ root+5*(label+raw.length+1)+2
    omega

private theorem pathQueryInit (word : List PathQuerySymbol) :
    initList steinerUnaryForestPathQueriesMachine word = pathQueryCfg (some .direction) word [] [] [] [] [] := by
  apply pathQueryCfg_eq <;> rfl

private theorem pathQueryDone (word : List PathQuerySymbol) :
    haltList steinerUnaryForestPathQueriesMachine word = pathQueryCfg none [] [] [] [] [] word := by
  apply pathQueryCfg_eq <;> rfl

private theorem pathQueryInputLength (outward : Bool) (root : ℕ) (labels : List ℕ) :
    (encodeSteinerUnaryForestPathQueries (outward,root,labels)).length =
      root+(encodeSteinerUnaryHistoryLabels labels).length+2 := by
  change (encodeSteinerUnaryHistoryLabels (root::labels)).length+1 = _
  rw [pathQueryLabelLength]

/-- The copied endpoint words and their delimiters use at most twice the input length. -/
theorem steinerUnaryForestPathQueriesAnswer_length_le (input : Bool × ℕ × List ℕ) :
    (steinerUnaryForestPathQueriesAnswer input).length ≤ 2*(encodeSteinerUnaryForestPathQueries input).length := by
  rcases input with ⟨outward,root,labels⟩
  have output := pathQueryOutputLength outward root labels
  rw [pathQueryInputLength]
  change (encodeSteinerUnaryArcRows (forestHistoryLinkQueries outward root labels)).length ≤
    2*(root+(encodeSteinerUnaryHistoryLabels labels).length+2)
  omega

/-- The native machine emits the exact ordered directed history queries in linear time. -/
def steinerUnaryForestPathQueriesMachine_run (input : Bool × ℕ × List ℕ) :
    let word := encodeSteinerUnaryForestPathQueries input
    TM2OutputsInTime steinerUnaryForestPathQueriesMachine word (some (steinerUnaryForestPathQueriesAnswer input))
      (7*word.length) := by
  rcases input with ⟨outward,root,labels⟩
  let output := steinerUnaryForestPathQueriesAnswer (outward,root,labels)
  let raw := encodeSteinerUnaryHistoryLabels labels
  have setup := pathQueryBegin outward root labels
  have loop := pathQueryLoop outward root labels []
  dsimp only at loop
  rw [List.append_nil] at loop
  have finish := pathQueryEmit output
  have run := pathQueryThen (pathQueryThen setup loop) finish
  change PathQueryRun (initList _ _) (haltList _ _) _
  rw [pathQueryInit,pathQueryDone]
  apply pathQueryWithin run
  change root+2+(root+5*raw.length+2)+(output.length+1) ≤ 7*(encodeSteinerUnaryForestPathQueries (outward,root,labels)).length
  rw [pathQueryInputLength]
  have size : output.length ≤ root+2*raw.length := pathQueryOutputLength outward root labels
  change root+2+(root+5*raw.length+2)+(output.length+1) ≤ 7*(root+raw.length+2)
  omega

/-- The ordered directed query rows have a uniform linear transition polynomial. -/
noncomputable def steinerUnaryForestPathQueriesMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestPathQueries id steinerUnaryForestPathQueriesAnswer where
  tm := steinerUnaryForestPathQueriesMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 7*Polynomial.X
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryForestPathQueriesMachine_run input

end OnlineReachabilityPreservers
