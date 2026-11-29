import OnlineReachabilityPreservers.SteinerForestRankQueries
import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryForestPathQueriesMachine

/-! Retain the directed query rows and append a separately marked copy of the final price pair. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev QueryPriceSymbol := Option Bool
private def queryPriceMark : QueryPriceSymbol := some false
private def queryPriceTally : QueryPriceSymbol := some true
private def queryPriceUnary (value : ℕ) : List QueryPriceSymbol := List.replicate value queryPriceTally

/-- The marked unary root precedes the original ordered query rows. -/
def encodeSteinerUnaryForestQueryPrice (input : ℕ × List (ℕ × ℕ)) : List (Option Bool) :=
  queryPriceUnary input.1 ++ queryPriceMark :: encodeSteinerUnaryArcRows input.2

/-- Preserve the history rows and mark the separate final price pair. -/
def steinerUnaryForestQueryPriceAnswer (input : ℕ × List (ℕ × ℕ)) : List (Option Bool) :=
  encodeSteinerUnaryArcRows input.2 ++ queryPriceMark ::
    encodeSteinerUnaryArcRows [steinerForestHistoryFinalQuery input.1 input.2]

private inductive QueryPriceLabel where
  | root | reverseRows | next | lastMark | lastTarget | lastSource | restoreLast
  | clearRoot | output | rootStart | rootCopy | rootSource
  deriving DecidableEq

private instance : Fintype QueryPriceLabel where
  elems := {.root,.reverseRows,.next,.lastMark,.lastTarget,.lastSource,.restoreLast,
    .clearRoot,.output,.rootStart,.rootCopy,.rootSource}
  complete label := by cases label <;> decide

private abbrev QueryPriceRegister := Option QueryPriceSymbol
private abbrev QueryPriceCode := StackMachineTag.Program (Fin 5) QueryPriceSymbol QueryPriceLabel QueryPriceRegister
private abbrev QueryPriceTapes := Fin 5 → List QueryPriceSymbol

private def queryPriceGoto (label : QueryPriceLabel) : QueryPriceCode :=
  load (fun _ => none) (goto fun _ => label)
private def queryPriceRead (slot : Fin 5) (continuation : QueryPriceCode) : QueryPriceCode :=
  pop slot (fun _ seen => seen) continuation
private def queryPricePush (slot : Fin 5) (symbol : QueryPriceSymbol) (continuation : QueryPriceCode) : QueryPriceCode :=
  push slot (fun _ => symbol) continuation
private def queryPriceDuplicate (symbol : QueryPriceSymbol) (after : QueryPriceLabel) : QueryPriceCode :=
  queryPricePush 3 symbol (queryPricePush 4 symbol (queryPriceGoto after))

private inductive QueryPriceMove where
  | root | reverseRows | restoreLast | output | rootSource

private def queryPriceSource : QueryPriceMove → Fin 5
  | .root | .reverseRows => 0
  | .restoreLast | .rootSource => 3
  | .output => 2

private def queryPriceDestination : QueryPriceMove → Fin 5
  | .root => 1
  | .reverseRows | .restoreLast => 2
  | .output | .rootSource => 4

private def queryPriceStop : QueryPriceMove → Option QueryPriceSymbol
  | .root => some queryPriceMark
  | _ => none

private def queryPriceInsert : QueryPriceMove → List QueryPriceSymbol
  | .rootSource => [queryPriceMark]
  | _ => []

private def queryPriceFrom : QueryPriceMove → QueryPriceLabel
  | .root => .root
  | .reverseRows => .reverseRows
  | .restoreLast => .restoreLast
  | .output => .output
  | .rootSource => .rootSource

private def queryPriceAfter : QueryPriceMove → Option QueryPriceLabel
  | .root => some .reverseRows
  | .reverseRows => some .next
  | .restoreLast => some .clearRoot
  | .output | .rootSource => none

private def queryPriceMove (mode : QueryPriceMove) :
    StackPrefixMove (Fin 5) QueryPriceSymbol QueryPriceLabel QueryPriceRegister where
  source := queryPriceSource mode
  destination := queryPriceDestination mode
  apart := by cases mode <;> decide
  delimiter := queryPriceStop mode
  insert := queryPriceInsert mode
  again := queryPriceFrom mode
  after := queryPriceAfter mode
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def queryPriceProgram : QueryPriceLabel → QueryPriceCode
  | .root => (queryPriceMove .root).code
  | .reverseRows => (queryPriceMove .reverseRows).code
  | .restoreLast => (queryPriceMove .restoreLast).code
  | .output => (queryPriceMove .output).code
  | .rootSource => (queryPriceMove .rootSource).code
  | .next => peek 2 (fun _ seen => seen) <|
      branch Option.isSome (queryPriceGoto .lastMark) (queryPriceGoto .rootStart)
  | .lastMark => queryPriceRead 2 (queryPriceDuplicate none .lastTarget)
  | .lastTarget => queryPriceRead 2 <| branch (fun seen => seen == some queryPriceTally)
      (queryPriceDuplicate queryPriceTally .lastTarget) (queryPriceDuplicate none .lastSource)
  | .lastSource => peek 2 (fun _ seen => seen) <| branch (fun seen => seen == some queryPriceTally)
      (queryPriceRead 2 (queryPriceDuplicate queryPriceTally .lastSource))
      (queryPricePush 4 queryPriceMark (queryPriceGoto .restoreLast))
  | .clearRoot => queryPriceRead 1 <| branch Option.isSome (queryPriceGoto .clearRoot) (queryPriceGoto .output)
  | .rootStart => queryPricePush 4 none (queryPriceGoto .rootCopy)
  | .rootCopy => queryPriceRead 1 <| branch Option.isSome
      (queryPriceDuplicate queryPriceTally .rootCopy) (queryPricePush 4 none (queryPriceGoto .rootSource))

/-- Keep all history rows and emit one separate final price query. -/
abbrev steinerUnaryForestQueryPriceMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 4
  Γ _ := QueryPriceSymbol
  Λ := QueryPriceLabel
  σ := QueryPriceRegister
  m := queryPriceProgram
  main := .root
  initialState := none

private def queryPriceTapes (raw root archive saved answer : List QueryPriceSymbol) : QueryPriceTapes :=
  ![raw,root,archive,saved,answer]

private def queryPriceCfg (label : Option QueryPriceLabel) (raw root archive saved answer : List QueryPriceSymbol) :
    steinerUnaryForestQueryPriceMachine.Cfg :=
  ⟨label,none,queryPriceTapes raw root archive saved answer⟩

private abbrev QueryPriceRun (a b : steinerUnaryForestQueryPriceMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestQueryPriceMachine.step a (some b) clock

private def queryPriceOne {a b : steinerUnaryForestQueryPriceMachine.Cfg}
    (step : steinerUnaryForestQueryPriceMachine.step a = some b) : QueryPriceRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def queryPriceThen {a b c : steinerUnaryForestQueryPriceMachine.Cfg} {x y : ℕ}
    (first : QueryPriceRun a b x) (next : QueryPriceRun b c y) : QueryPriceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def queryPriceWithin {a b : steinerUnaryForestQueryPriceMachine.Cfg} {x y : ℕ}
    (run : QueryPriceRun a b x) (fits : x ≤ y) : QueryPriceRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem queryPriceCfg_eq {c : steinerUnaryForestQueryPriceMachine.Cfg} {state : Option QueryPriceLabel}
    {raw root archive saved answer : List QueryPriceSymbol}
    (label : c.l = state) (register : c.var = none)
    (s0 : c.stk 0 = raw) (s1 : c.stk 1 = root) (s2 : c.stk 2 = archive)
    (s3 : c.stk 3 = saved) (s4 : c.stk 4 = answer) :
    c = queryPriceCfg state raw root archive saved answer := by
  rcases c with ⟨old,seen,tapes⟩
  cases label
  cases register
  apply congrArg (fun word => (⟨old,none,word⟩ : steinerUnaryForestQueryPriceMachine.Cfg))
  funext slot
  fin_cases slot <;> first | exact s0 | exact s1 | exact s2 | exact s3 | exact s4

private abbrev queryPriceExecuted (label : QueryPriceLabel) (raw root archive saved answer : List QueryPriceSymbol) :
    steinerUnaryForestQueryPriceMachine.Cfg :=
  TM2.stepAux (queryPriceProgram label) none (queryPriceTapes raw root archive saved answer)

private theorem queryPriceStep {label : QueryPriceLabel} {state : Option QueryPriceLabel}
    {raw root archive saved answer raw' root' archive' saved' answer' : List QueryPriceSymbol}
    (next : (queryPriceExecuted label raw root archive saved answer).l = state)
    (register : (queryPriceExecuted label raw root archive saved answer).var = none)
    (s0 : (queryPriceExecuted label raw root archive saved answer).stk 0 = raw')
    (s1 : (queryPriceExecuted label raw root archive saved answer).stk 1 = root')
    (s2 : (queryPriceExecuted label raw root archive saved answer).stk 2 = archive')
    (s3 : (queryPriceExecuted label raw root archive saved answer).stk 3 = saved')
    (s4 : (queryPriceExecuted label raw root archive saved answer).stk 4 = answer') :
    steinerUnaryForestQueryPriceMachine.step (queryPriceCfg (some label) raw root archive saved answer) =
      some (queryPriceCfg state raw' root' archive' saved' answer') :=
  congrArg some (queryPriceCfg_eq next register s0 s1 s2 s3 s4)

private inductive QueryPriceField where
  | target | source | root

private def queryPriceFieldCfg (field : QueryPriceField) (word held saved answer : List QueryPriceSymbol) :
    steinerUnaryForestQueryPriceMachine.Cfg :=
  match field with
  | .target => queryPriceCfg (some .lastTarget) [] held word saved answer
  | .source => queryPriceCfg (some .lastSource) [] held word saved answer
  | .root => queryPriceCfg (some .rootCopy) [] word [] saved answer

private theorem queryPriceTallyStep (field : QueryPriceField) (word held saved answer : List QueryPriceSymbol) :
    steinerUnaryForestQueryPriceMachine.step (queryPriceFieldCfg field (queryPriceTally::word) held saved answer) =
      some (queryPriceFieldCfg field word held (queryPriceTally::saved) (queryPriceTally::answer)) := by
  cases field <;> apply queryPriceStep <;> rfl

private def queryPriceTallies (field : QueryPriceField) (count : ℕ) (word held saved answer : List QueryPriceSymbol) :
    QueryPriceRun (queryPriceFieldCfg field (queryPriceUnary count++word) held saved answer)
      (queryPriceFieldCfg field word held (queryPriceUnary count++saved) (queryPriceUnary count++answer)) count := by
  induction count generalizing saved answer with
  | zero => exact ⟨⟨0,rfl⟩,le_rfl⟩
  | succ count ih =>
    have read := queryPriceOne (queryPriceTallyStep field (queryPriceUnary count++word) held saved answer)
    have later := ih (queryPriceTally::saved) (queryPriceTally::answer)
    have addTally (word : List QueryPriceSymbol) :
        queryPriceUnary count++queryPriceTally::word = queryPriceUnary (count+1)++word := by
      simp only [queryPriceUnary,List.replicate_add,List.replicate_one,List.append_assoc,List.singleton_append]
    rw [addTally saved,addTally answer] at later
    simpa only [queryPriceUnary,List.replicate_succ,List.cons_append,Nat.add_comm] using queryPriceThen read later

private theorem queryPriceNextStep (root archive : List QueryPriceSymbol) :
    steinerUnaryForestQueryPriceMachine.step (queryPriceCfg (some .next) [] root archive [] []) =
      some (queryPriceCfg (some (if archive.isEmpty then .rootStart else .lastMark)) [] root archive [] []) := by
  cases archive <;> apply queryPriceStep <;> rfl

private theorem queryPriceLastMarkStep (root next : List QueryPriceSymbol) :
    steinerUnaryForestQueryPriceMachine.step (queryPriceCfg (some .lastMark) [] root (none::next) [] []) =
      some (queryPriceCfg (some .lastTarget) [] root next [none] [none]) := by
  apply queryPriceStep <;> rfl

private theorem queryPriceBetweenStep (root word saved answer : List QueryPriceSymbol) :
    steinerUnaryForestQueryPriceMachine.step (queryPriceCfg (some .lastTarget) [] root (none::word) saved answer) =
      some (queryPriceCfg (some .lastSource) [] root word (none::saved) (none::answer)) := by
  apply queryPriceStep <;> rfl

private theorem queryPriceAfterSource (root word saved answer : List QueryPriceSymbol)
    (stop : word.head? ≠ some queryPriceTally) :
    steinerUnaryForestQueryPriceMachine.step (queryPriceCfg (some .lastSource) [] root word saved answer) =
      some (queryPriceCfg (some .restoreLast) [] root word saved (queryPriceMark::answer)) := by
  cases word with
  | nil => apply queryPriceStep <;> rfl
  | cons mark rest =>
    fin_cases mark <;> simp [queryPriceTally] at stop
    all_goals apply queryPriceStep <;> rfl

private theorem queryPriceRootStart (root : List QueryPriceSymbol) :
    steinerUnaryForestQueryPriceMachine.step (queryPriceCfg (some .rootStart) [] root [] [] []) =
      some (queryPriceCfg (some .rootCopy) [] root [] [] [none]) := by
  apply queryPriceStep <;> rfl

private theorem queryPriceRootCopied (saved answer : List QueryPriceSymbol) :
    steinerUnaryForestQueryPriceMachine.step (queryPriceCfg (some .rootCopy) [] [] [] saved answer) =
      some (queryPriceCfg (some .rootSource) [] [] [] saved (none::answer)) := by
  apply queryPriceStep <;> rfl

private theorem queryPriceClearStep (root archive answer : List QueryPriceSymbol) :
    steinerUnaryForestQueryPriceMachine.step (queryPriceCfg (some .clearRoot) [] root archive [] answer) =
      some (queryPriceCfg (some (if root.isEmpty then .output else .clearRoot)) [] root.tail archive [] answer) := by
  cases root <;> apply queryPriceStep <;> rfl

private def queryPriceClear (root archive answer : List QueryPriceSymbol) :
    QueryPriceRun (queryPriceCfg (some .clearRoot) [] root archive [] answer)
      (queryPriceCfg (some .output) [] [] archive [] answer) (root.length+1) := by
  induction root with
  | nil => exact queryPriceOne (queryPriceClearStep [] archive answer)
  | cons value root ih =>
    have step := queryPriceOne (queryPriceClearStep (value::root) archive answer)
    simpa only [List.isEmpty_cons,Bool.false_eq_true,ite_false,List.tail_cons,List.length_cons,Nat.add_comm] using
      queryPriceThen step ih

private theorem queryPriceMoveCode (mode : QueryPriceMove) :
    queryPriceProgram (queryPriceMove mode).again = (queryPriceMove mode).code := by cases mode <;> rfl

private def queryPriceTransfer (mode : QueryPriceMove) (word tail : List QueryPriceSymbol)
    (tapes assembled : QueryPriceTapes)
    (shape : tapes (queryPriceSource mode) = word++tail)
    (allowed : ∀ value ∈ word, (queryPriceMove mode).accept (some value) = true)
    (stop : (queryPriceMove mode).accept tail.head? = false)
    (arrange : (queryPriceMove mode).afterTapes word tail tapes = assembled) :
    QueryPriceRun ⟨some (queryPriceFrom mode),none,tapes⟩ ⟨queryPriceAfter mode,none,assembled⟩ (word.length+1) := by
  have run := (queryPriceMove mode).run (queryPriceMoveCode mode) word tail tapes shape allowed stop
  rw [arrange] at run
  exact run

private def queryPriceTransferAll (mode : QueryPriceMove) (word : List QueryPriceSymbol)
    (tapes assembled : QueryPriceTapes)
    (shape : tapes (queryPriceSource mode) = word) (accept : (queryPriceMove mode).delimiter = none)
    (arrange : (queryPriceMove mode).afterTapes word [] tapes = assembled) :
    QueryPriceRun ⟨some (queryPriceFrom mode),none,tapes⟩ ⟨queryPriceAfter mode,none,assembled⟩ (word.length+1) := by
  have run := (queryPriceMove mode).runAll (queryPriceMoveCode mode) word tapes shape accept
  rw [arrange] at run
  exact run

private theorem queryPriceRow (source target : ℕ) :
    encodeSteinerUnaryArcRows [(source,target)] =
      queryPriceUnary source ++ none :: (queryPriceUnary target ++ [none]) := by
  rw [encodeSteinerUnaryArcRows_cons]
  rfl

private def queryPricePrepare (root : ℕ) (word : List QueryPriceSymbol) :
    QueryPriceRun (queryPriceCfg (some .root) (queryPriceUnary root++queryPriceMark::word) [] [] [] [])
      (queryPriceCfg (some .next) [] (queryPriceUnary root) word.reverse [] []) (root+word.length+2) := by
  let before := queryPriceTapes (queryPriceUnary root++queryPriceMark::word) [] [] [] []
  let separated := queryPriceTapes word (queryPriceUnary root) [] [] []
  let archived := queryPriceTapes [] (queryPriceUnary root) word.reverse [] []
  have accept (value : QueryPriceSymbol) (seen : value ∈ queryPriceUnary root) :
      (queryPriceMove .root).accept (some value) = true := by
    obtain rfl := List.eq_of_mem_replicate seen
    rfl
  have split : QueryPriceRun (queryPriceCfg (some .root) (queryPriceUnary root++queryPriceMark::word) [] [] [] [])
      (queryPriceCfg (some .reverseRows) word (queryPriceUnary root) [] [] []) (root+1) := by
    have rootLength : (queryPriceUnary root).length = root := List.length_replicate
    have run := queryPriceTransfer .root (queryPriceUnary root) (queryPriceMark::word) before separated rfl accept rfl (by
      funext slot
      fin_cases slot <;> first | rfl |
        change (queryPriceUnary root).reverse++[] = queryPriceUnary root
        simp only [queryPriceUnary,List.reverse_replicate,List.append_nil])
    rw [rootLength] at run
    exact run
  have reverse : QueryPriceRun (queryPriceCfg (some .reverseRows) word (queryPriceUnary root) [] [] [])
      (queryPriceCfg (some .next) [] (queryPriceUnary root) word.reverse [] []) (word.length+1) := by
    refine queryPriceTransferAll .reverseRows word separated archived rfl rfl ?_
    funext slot
    fin_cases slot <;> first | rfl | exact List.append_nil _
  exact queryPriceWithin (queryPriceThen split reverse) (by omega)

private def queryPriceEmpty (root : ℕ) :
    QueryPriceRun (queryPriceCfg (some .next) [] (queryPriceUnary root) [] [] [])
      (queryPriceCfg none [] [] [] [] (queryPriceMark::encodeSteinerUnaryArcRows [(root,root)])) (2*root+4) := by
  let U := queryPriceUnary root
  let before := queryPriceTapes [] [] [] U (none::(U++[none]))
  let after := queryPriceTapes [] [] [] [] (queryPriceMark::encodeSteinerUnaryArcRows [(root,root)])
  have branch := queryPriceOne (queryPriceNextStep U [])
  have startRoot := queryPriceOne (queryPriceRootStart U)
  have copy := queryPriceTallies .root root [] [] [] [none]
  simp only [List.append_nil] at copy
  have close := queryPriceOne (queryPriceRootCopied U (U++[none]))
  have emit : QueryPriceRun (queryPriceCfg (some .rootSource) [] [] [] U (none::(U++[none])))
      (queryPriceCfg none [] [] [] [] (queryPriceMark::encodeSteinerUnaryArcRows [(root,root)])) (root+1) := by
    have run := queryPriceTransferAll .rootSource U before after rfl rfl (by
      funext slot
      fin_cases slot <;> first | rfl |
        change [queryPriceMark]++U.reverse++none::(U++[none]) =
          queryPriceMark::encodeSteinerUnaryArcRows [(root,root)]
        simp only [queryPriceRow,U,queryPriceUnary,List.reverse_replicate,List.cons_append,List.nil_append])
    have length : U.length = root := List.length_replicate
    rw [length] at run
    exact run
  exact queryPriceWithin (queryPriceThen (queryPriceThen (queryPriceThen (queryPriceThen branch startRoot) copy) close) emit) (by omega)

private def queryPriceExtract (root source target : ℕ) (earlier : List QueryPriceSymbol)
    (stop : earlier.head? ≠ some queryPriceTally) :
    let pair := encodeSteinerUnaryArcRows [(source,target)]
    let archive := pair.reverse++earlier
    QueryPriceRun (queryPriceCfg (some .next) [] (queryPriceUnary root) archive [] [])
      (queryPriceCfg (some .clearRoot) [] (queryPriceUnary root) archive [] (queryPriceMark::pair))
      (2*source+2*target+7) := by
  let rootWord := queryPriceUnary root
  let U := queryPriceUnary source
  let V := queryPriceUnary target
  let pair := encodeSteinerUnaryArcRows [(source,target)]
  let archive := pair.reverse++earlier
  let beforeTarget := V++none::(U++earlier)
  let beforeSource := U++earlier
  let completedTarget := V++[none]
  have archiveShape : archive = none::beforeTarget := encodeSteinerUnaryArcRow_reverse_append source target earlier
  have branch := queryPriceOne (queryPriceNextStep rootWord (none::beforeTarget))
  have mark := queryPriceOne (queryPriceLastMarkStep rootWord beforeTarget)
  have targetRun := queryPriceTallies .target target (none::beforeSource) rootWord [none] [none]
  have between := queryPriceOne (queryPriceBetweenStep rootWord beforeSource completedTarget completedTarget)
  have sourceRun := queryPriceTallies .source source earlier rootWord (none::completedTarget) (none::completedTarget)
  have pairWord : U++none::completedTarget = pair := (queryPriceRow source target).symm
  rw [pairWord] at sourceRun
  have stopRun := queryPriceOne (queryPriceAfterSource rootWord earlier pair pair stop)
  let pending := queryPriceTapes [] rootWord earlier pair (queryPriceMark::pair)
  let restored := queryPriceTapes [] rootWord archive [] (queryPriceMark::pair)
  have put : QueryPriceRun (queryPriceCfg (some .restoreLast) [] rootWord earlier pair (queryPriceMark::pair))
      (queryPriceCfg (some .clearRoot) [] rootWord archive [] (queryPriceMark::pair)) (source+target+3) := by
    have run := queryPriceTransferAll .restoreLast pair pending restored rfl rfl (by
      funext slot
      fin_cases slot <;> rfl)
    have length : pair.length = source+target+2 := by
      dsimp only [pair]
      rw [queryPriceRow]
      simp only [queryPriceUnary,List.length_replicate,List.length_append,List.length_cons,List.length_nil]
      omega
    rw [length] at run
    exact run
  have scan := queryPriceThen (queryPriceThen (queryPriceThen (queryPriceThen branch mark) targetRun) between) sourceRun
  change QueryPriceRun (queryPriceCfg (some .next) [] rootWord archive [] [])
    (queryPriceCfg (some .clearRoot) [] rootWord archive [] (queryPriceMark::pair)) _
  rw [archiveShape]
  rw [archiveShape] at put
  exact queryPriceWithin (queryPriceThen (queryPriceThen scan stopRun) put) (by omega)

private def queryPriceEmit (word tail : List QueryPriceSymbol) :
    QueryPriceRun (queryPriceCfg (some .output) [] [] word.reverse [] tail)
      (queryPriceCfg none [] [] [] [] (word++tail)) (word.length+1) := by
  let before := queryPriceTapes [] [] word.reverse [] tail
  let after := queryPriceTapes [] [] [] [] (word++tail)
  have run := queryPriceTransferAll .output word.reverse before after rfl rfl (by
    funext slot
    fin_cases slot <;> first | rfl | exact congrArg (fun left => left++tail) (List.reverse_reverse _))
  rw [List.length_reverse] at run
  exact run

private inductive QueryPriceRowsView (rows : List (ℕ × ℕ)) where
  | empty (shape : rows = [])
  | last (earlier : List (ℕ × ℕ)) (source target : ℕ) (shape : rows = earlier++[(source,target)])

private def queryPriceRowsCases (rows : List (ℕ × ℕ)) : QueryPriceRowsView rows := by
  by_cases empty : rows = []
  · exact .empty empty
  · let last := rows.getLast empty
    exact .last rows.dropLast last.1 last.2 (List.dropLast_append_getLast empty).symm

private theorem queryPriceEarlierStop (rows : List (ℕ × ℕ)) :
    (encodeSteinerUnaryArcRows rows).reverse.head? ≠ some queryPriceTally := by
  rcases queryPriceRowsCases rows with ⟨rfl⟩ | ⟨earlier,source,target,rfl⟩
  · decide
  · rw [encodeSteinerUnaryArcRows_append,List.reverse_append,encodeSteinerUnaryArcRow_reverse_append]
    change some (none : QueryPriceSymbol) ≠ some queryPriceTally
    decide

private theorem queryPriceInit (word : List QueryPriceSymbol) :
    initList steinerUnaryForestQueryPriceMachine word = queryPriceCfg (some .root) word [] [] [] [] := by
  apply queryPriceCfg_eq <;> rfl

private theorem queryPriceDone (word : List QueryPriceSymbol) :
    haltList steinerUnaryForestQueryPriceMachine word = queryPriceCfg none [] [] [] [] word := by
  apply queryPriceCfg_eq <;> rfl

private theorem queryPriceInputLength (root : ℕ) (rows : List (ℕ × ℕ)) :
    (encodeSteinerUnaryForestQueryPrice (root,rows)).length = root+(encodeSteinerUnaryArcRows rows).length+1 := by
  simp only [encodeSteinerUnaryForestQueryPrice,queryPriceUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem queryPricePairLength (source target : ℕ) :
    (encodeSteinerUnaryArcRows [(source,target)]).length = source+target+2 := by
  rw [queryPriceRow]
  simp only [queryPriceUnary,List.length_append,List.length_cons,List.length_replicate,List.length_nil]
  omega

private theorem queryPriceLastPair (root source target : ℕ) (earlier : List (ℕ × ℕ)) :
    steinerForestHistoryFinalQuery root (earlier++[(source,target)]) = (source,target) := by
  simp [steinerForestHistoryFinalQuery,List.getLastD_eq_getLast?]

private theorem queryPricePairFits (source target : ℕ) (earlier : List (ℕ × ℕ)) :
    source+target+2 ≤ (encodeSteinerUnaryArcRows (earlier++[(source,target)])).length := by
  rw [encodeSteinerUnaryArcRows_append,List.length_append,queryPricePairLength]
  omega

/-- The output preserves every row and contains just one additional marked pair. -/
theorem steinerUnaryForestQueryPriceAnswer_length_le (input : ℕ × List (ℕ × ℕ)) :
    (steinerUnaryForestQueryPriceAnswer input).length ≤ 2*(encodeSteinerUnaryForestQueryPrice input).length+1 := by
  rcases input with ⟨root,rows⟩
  rw [queryPriceInputLength]
  rcases queryPriceRowsCases rows with ⟨rfl⟩ | ⟨earlier,source,target,rfl⟩
  · change (queryPriceMark::encodeSteinerUnaryArcRows [(root,root)]).length ≤ 2*(root+0+1)+1
    rw [List.length_cons,queryPricePairLength]
    omega
  · have size := queryPricePairFits source target earlier
    simp only [steinerUnaryForestQueryPriceAnswer,queryPriceLastPair,List.length_append,List.length_cons,queryPricePairLength]
    omega

/-- Generate the separate price pair while keeping all of the supplied history query rows in order. -/
def steinerUnaryForestQueryPriceMachine_run (input : ℕ × List (ℕ × ℕ)) :
    let word := encodeSteinerUnaryForestQueryPrice input
    TM2OutputsInTime steinerUnaryForestQueryPriceMachine word (some (steinerUnaryForestQueryPriceAnswer input))
      (4*word.length+3) := by
  rcases input with ⟨root,rows⟩
  change QueryPriceRun (initList _ _) (haltList _ _) _
  rw [queryPriceInit,queryPriceDone]
  rcases queryPriceRowsCases rows with ⟨rfl⟩ | ⟨earlier,source,target,rfl⟩
  · have load := queryPricePrepare root []
    have finish := queryPriceEmpty root
    apply queryPriceWithin (queryPriceThen load finish)
    rw [queryPriceInputLength]
    change root+0+2+(2*root+4) ≤ 4*(root+0+1)+3
    omega
  · let rows := earlier++[(source,target)]
    let word := encodeSteinerUnaryArcRows rows
    let pair := encodeSteinerUnaryArcRows [(source,target)]
    let tail := queryPriceMark::pair
    have setup := queryPricePrepare root word
    have extract := queryPriceExtract root source target (encodeSteinerUnaryArcRows earlier).reverse (queryPriceEarlierStop earlier)
    have archive : pair.reverse++(encodeSteinerUnaryArcRows earlier).reverse = word.reverse := by
      dsimp only [word,rows,pair]
      rw [encodeSteinerUnaryArcRows_append,List.reverse_append]
    dsimp only at extract
    rw [archive] at extract
    have clear := queryPriceClear (queryPriceUnary root) word.reverse tail
    have rootLength : (queryPriceUnary root).length = root := List.length_replicate
    rw [rootLength] at clear
    have emit := queryPriceEmit word tail
    have exactWord : word++tail = steinerUnaryForestQueryPriceAnswer (root,rows) := by
      simp only [steinerUnaryForestQueryPriceAnswer,rows,word,tail,pair,queryPriceLastPair]
    rw [exactWord] at emit
    apply queryPriceWithin (queryPriceThen (queryPriceThen (queryPriceThen setup extract) clear) emit)
    rw [queryPriceInputLength]
    change root+word.length+2+(2*source+2*target+7)+(root+1)+(word.length+1) ≤ 4*(root+word.length+1)+3
    have size : source+target+2 ≤ word.length := queryPricePairFits source target earlier
    omega

/-- Framing the final price pair has a uniform linear transition polynomial. -/
noncomputable def steinerUnaryForestQueryPriceMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestQueryPrice id steinerUnaryForestQueryPriceAnswer where
  tm := steinerUnaryForestQueryPriceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 4*Polynomial.X+Polynomial.C 3
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryForestQueryPriceMachine_run input

/-- For a selected forest arc the appended row is its exact directed price query. -/
def steinerUnaryForestQueryPriceMachine_run_frame {left right : SteinerForestRankFields}
    {frame : SteinerForestArcQueryFrame} (selected : steinerForestFieldsArcQueryFrame left right = some frame) :
    let word := encodeSteinerUnaryForestQueryPrice (left.root,frame.history)
    TM2OutputsInTime steinerUnaryForestQueryPriceMachine word
      (some (encodeSteinerUnaryArcRows frame.history ++ some false :: encodeSteinerUnaryArcRows [frame.price]))
      (4*word.length+3) := by
  have price := steinerForestFieldsArcQueryFrame_price selected
  simpa only [steinerUnaryForestQueryPriceAnswer,queryPriceMark,← price] using
    steinerUnaryForestQueryPriceMachine_run (left.root,frame.history)

end OnlineReachabilityPreservers
