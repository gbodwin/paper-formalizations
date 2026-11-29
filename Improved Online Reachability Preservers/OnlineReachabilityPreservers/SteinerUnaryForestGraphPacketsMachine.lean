import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryForestArcPriceMachine
import OnlineReachabilityPreservers.SteinerUnaryForestQueryPriceMachine

/-! Build the repeated graph lookup packets from one supplied graph and ordered endpoint rows. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The shared graph and cap words, together with ordered numeric query endpoints. -/
structure SteinerForestGraphPacketsInput where
  cap : List SteinerUnaryCappedRowsSymbol
  graph : List SteinerUnaryCappedRowsSymbol
  history : List (ℕ × ℕ)
  price : ℕ × ℕ

private abbrev GraphPacketSymbol := SteinerForestArcPriceSymbol
private def graphPacketRaw (symbol : SteinerUnaryCappedRowsSymbol) : GraphPacketSymbol := Sum.inr (Sum.inr symbol)
private def graphPacketField (symbol : Option Bool) : GraphPacketSymbol := graphPacketRaw (Sum.inr symbol)
private def graphPacketTally : GraphPacketSymbol := graphPacketField (some true)
private def graphPacketFieldEnd : GraphPacketSymbol := graphPacketField none
private def graphPacketLastMark : GraphPacketSymbol := graphPacketField (some false)
private def graphPacketEnd : GraphPacketSymbol := Sum.inr (Sum.inl ())
private def graphPacketUnary (value : ℕ) : List GraphPacketSymbol := List.replicate value graphPacketTally

private def graphPacketRows (history : List (ℕ × ℕ)) (price : ℕ × ℕ) : List GraphPacketSymbol :=
  (encodeSteinerUnaryArcRows history ++ some false :: encodeSteinerUnaryArcRows [price]).map graphPacketField


/-- The graph and cap are supplied once. The price separator is between the two sets of query rows. -/
def encodeSteinerUnaryForestGraphPackets (input : SteinerForestGraphPacketsInput) : List SteinerForestArcPriceSymbol :=
  input.cap.map graphPacketRaw ++ graphPacketEnd ::
    (input.graph.map graphPacketRaw ++ graphPacketEnd :: graphPacketRows input.history input.price)

private def graphPacketOne (cap graph : List SteinerUnaryCappedRowsSymbol) (last : Bool) (pair : ℕ × ℕ) :
    List GraphPacketSymbol :=
  Sum.inl last :: ((cap ++ (encodeSteinerUnaryRoundPriorVector [pair.2,pair.1] ++ graph)).map graphPacketRaw ++ [graphPacketEnd])

/-- Each output packet has the corresponding flag, the shared cap, its ordered lookup fields and the shared graph. -/
def steinerUnaryForestGraphPacketsAnswer (input : SteinerForestGraphPacketsInput) : List SteinerForestArcPriceSymbol :=
  input.history.flatMap (graphPacketOne input.cap input.graph false) ++ graphPacketOne input.cap input.graph true input.price

private inductive GraphPacketLabel where
  | readCap | readGraph | next | reverseCap (last : Bool) | copyCap (last : Bool)
  | source (last : Bool) | target (last : Bool) | savedSource (last : Bool)
  | reverseGraph (last : Bool) | copyGraph (last : Bool) | finishPacket (last : Bool)
  | clearCap | clearGraph | output
  deriving Fintype

private abbrev GraphPacketRegister := Option GraphPacketSymbol
private abbrev GraphPacketTapes := Fin 7 → List GraphPacketSymbol
private abbrev GraphPacketCode := StackMachineTag.Program (Fin 7) GraphPacketSymbol GraphPacketLabel GraphPacketRegister

private def graphPacketGoto (label : GraphPacketLabel) : GraphPacketCode :=
  load (fun _ => none) (goto fun _ => label)
private def graphPacketRead (slot : Fin 7) (continuation : GraphPacketCode) : GraphPacketCode :=
  pop slot (fun _ seen => seen) continuation
private def graphPacketPush (slot : Fin 7) (symbol : GraphPacketSymbol) (continuation : GraphPacketCode) : GraphPacketCode :=
  push slot (fun _ => symbol) continuation
private def graphPacketPushSeen (slot : Fin 7) (continuation : GraphPacketCode) : GraphPacketCode :=
  push slot (fun seen => seen.getD graphPacketEnd) continuation

private inductive GraphPacketMove where
  | readCap | readGraph | reverseCap (last : Bool)
  | source (last : Bool) | target (last : Bool) | savedSource (last : Bool)
  | reverseGraph (last : Bool) | output

private def graphPacketSource : GraphPacketMove → Fin 7
  | .readCap | .readGraph | .source _ | .target _ => 0
  | .reverseCap _ => 1
  | .reverseGraph _ => 2
  | .savedSource _ => 4
  | .output => 5

private def graphPacketDest : GraphPacketMove → Fin 7
  | .readCap => 1
  | .readGraph => 2
  | .reverseCap _ | .reverseGraph _ => 3
  | .source _ => 4
  | .target _ | .savedSource _ => 5
  | .output => 6

private def graphPacketStop : GraphPacketMove → Option GraphPacketSymbol
  | .readCap | .readGraph => some graphPacketEnd
  | .source _ | .target _ => some graphPacketFieldEnd
  | _ => none

private def graphPacketInsert : GraphPacketMove → List GraphPacketSymbol
  | .target _ | .savedSource _ => [graphPacketFieldEnd]
  | _ => []

private def graphPacketFrom : GraphPacketMove → GraphPacketLabel
  | .readCap => .readCap
  | .readGraph => .readGraph
  | .reverseCap last => .reverseCap last
  | .source last => .source last
  | .target last => .target last
  | .savedSource last => .savedSource last
  | .reverseGraph last => .reverseGraph last
  | .output => .output

private def graphPacketAfter : GraphPacketMove → Option GraphPacketLabel
  | .readCap => some .readGraph
  | .readGraph => some .next
  | .reverseCap last => some (.copyCap last)
  | .source last => some (.target last)
  | .target last => some (.savedSource last)
  | .savedSource last => some (.reverseGraph last)
  | .reverseGraph last => some (.copyGraph last)
  | .output => none

private def graphPacketMove (mode : GraphPacketMove) :
    StackPrefixMove (Fin 7) GraphPacketSymbol GraphPacketLabel GraphPacketRegister where
  source := graphPacketSource mode
  destination := graphPacketDest mode
  apart := by
    cases mode with
    | reverseCap last | source last | target last | savedSource last | reverseGraph last => cases last <;> decide
    | _ => decide
  delimiter := graphPacketStop mode
  insert := graphPacketInsert mode
  again := graphPacketFrom mode
  after := graphPacketAfter mode
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def graphPacketCopyCode (slot : Fin 7) (again after : GraphPacketLabel) : GraphPacketCode :=
  graphPacketRead 3 <| branch Option.isSome
    (graphPacketPushSeen slot (graphPacketPushSeen 5 (graphPacketGoto again))) (graphPacketGoto after)

private def graphPacketClearCode (slot : Fin 7) (again after : GraphPacketLabel) : GraphPacketCode :=
  graphPacketRead slot <| branch Option.isSome (graphPacketGoto again) (graphPacketGoto after)

private def graphPacketProgram : GraphPacketLabel → GraphPacketCode
  | .readCap => (graphPacketMove .readCap).code
  | .readGraph => (graphPacketMove .readGraph).code
  | .reverseCap last => (graphPacketMove (.reverseCap last)).code
  | .source last => (graphPacketMove (.source last)).code
  | .target last => (graphPacketMove (.target last)).code
  | .savedSource last => (graphPacketMove (.savedSource last)).code
  | .reverseGraph last => (graphPacketMove (.reverseGraph last)).code
  | .output => (graphPacketMove .output).code
  | .next => peek 0 (fun _ seen => seen) <| branch (fun seen => seen == some graphPacketLastMark)
      (graphPacketRead 0 (graphPacketPush 5 (Sum.inl true) (graphPacketGoto (.reverseCap true))))
      (graphPacketPush 5 (Sum.inl false) (graphPacketGoto (.reverseCap false)))
  | .copyCap last => graphPacketCopyCode 1 (.copyCap last) (.source last)
  | .copyGraph last => graphPacketCopyCode 2 (.copyGraph last) (.finishPacket last)
  | .finishPacket last => graphPacketPush 5 graphPacketEnd (graphPacketGoto (if last then .clearCap else .next))
  | .clearCap => graphPacketClearCode 1 .clearCap .clearGraph
  | .clearGraph => graphPacketClearCode 2 .clearGraph .output

/-- Reuse the original graph for every native packet and distinguish the final price lookup. -/
abbrev steinerUnaryForestGraphPacketsMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 6
  Γ _ := GraphPacketSymbol
  Λ := GraphPacketLabel
  σ := GraphPacketRegister
  m := graphPacketProgram
  main := .readCap
  initialState := none

private def graphPacketTapes (raw cap graph scratch source archive answer : List GraphPacketSymbol) : GraphPacketTapes :=
  ![raw,cap,graph,scratch,source,archive,answer]

private def graphPacketCfg (label : Option GraphPacketLabel) (raw cap graph scratch source archive answer : List GraphPacketSymbol) :
    steinerUnaryForestGraphPacketsMachine.Cfg :=
  ⟨label,none,graphPacketTapes raw cap graph scratch source archive answer⟩

private abbrev GraphPacketRun (a b : steinerUnaryForestGraphPacketsMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestGraphPacketsMachine.step a (some b) clock

private def graphPacketStep {a b : steinerUnaryForestGraphPacketsMachine.Cfg}
    (step : steinerUnaryForestGraphPacketsMachine.step a = some b) : GraphPacketRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def graphPacketThen {a b c : steinerUnaryForestGraphPacketsMachine.Cfg} {x y : ℕ}
    (first : GraphPacketRun a b x) (next : GraphPacketRun b c y) : GraphPacketRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def graphPacketWithin {a b : steinerUnaryForestGraphPacketsMachine.Cfg} {x y : ℕ}
    (run : GraphPacketRun a b x) (fits : x ≤ y) : GraphPacketRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem graphPacketCfg_eq {c : steinerUnaryForestGraphPacketsMachine.Cfg} {state : Option GraphPacketLabel}
    {raw cap graph scratch source archive answer : List GraphPacketSymbol}
    (label : c.l = state) (register : c.var = none)
    (s0 : c.stk 0 = raw) (s1 : c.stk 1 = cap) (s2 : c.stk 2 = graph)
    (s3 : c.stk 3 = scratch) (s4 : c.stk 4 = source) (s5 : c.stk 5 = archive) (s6 : c.stk 6 = answer) :
    c = graphPacketCfg state raw cap graph scratch source archive answer := by
  rcases c with ⟨old,seen,tapes⟩
  cases label
  cases register
  apply congrArg (fun word => (⟨old,none,word⟩ : steinerUnaryForestGraphPacketsMachine.Cfg))
  funext slot
  fin_cases slot <;> first | exact s0 | exact s1 | exact s2 | exact s3 | exact s4 | exact s5 | exact s6

private abbrev graphPacketExecuted (label : GraphPacketLabel) (raw cap graph scratch source archive answer : List GraphPacketSymbol) :
    steinerUnaryForestGraphPacketsMachine.Cfg :=
  TM2.stepAux (graphPacketProgram label) none (graphPacketTapes raw cap graph scratch source archive answer)

private theorem graphPacketTransition {label : GraphPacketLabel} {state : Option GraphPacketLabel}
    {raw cap graph scratch source archive answer raw' cap' graph' scratch' source' archive' answer' : List GraphPacketSymbol}
    (next : (graphPacketExecuted label raw cap graph scratch source archive answer).l = state)
    (register : (graphPacketExecuted label raw cap graph scratch source archive answer).var = none)
    (s0 : (graphPacketExecuted label raw cap graph scratch source archive answer).stk 0 = raw')
    (s1 : (graphPacketExecuted label raw cap graph scratch source archive answer).stk 1 = cap')
    (s2 : (graphPacketExecuted label raw cap graph scratch source archive answer).stk 2 = graph')
    (s3 : (graphPacketExecuted label raw cap graph scratch source archive answer).stk 3 = scratch')
    (s4 : (graphPacketExecuted label raw cap graph scratch source archive answer).stk 4 = source')
    (s5 : (graphPacketExecuted label raw cap graph scratch source archive answer).stk 5 = archive')
    (s6 : (graphPacketExecuted label raw cap graph scratch source archive answer).stk 6 = answer') :
    steinerUnaryForestGraphPacketsMachine.step (graphPacketCfg (some label) raw cap graph scratch source archive answer) =
      some (graphPacketCfg state raw' cap' graph' scratch' source' archive' answer') :=
  congrArg some (graphPacketCfg_eq next register s0 s1 s2 s3 s4 s5 s6)

private def graphPacketPairWord (source target : ℕ) (rest : List GraphPacketSymbol) : List GraphPacketSymbol :=
  graphPacketUnary source ++ graphPacketFieldEnd :: (graphPacketUnary target ++ graphPacketFieldEnd :: rest)

private theorem graphPacketNextStep (last : Bool) (source target : ℕ)
    (rest cap graph archive : List GraphPacketSymbol) :
    steinerUnaryForestGraphPacketsMachine.step (graphPacketCfg (some .next)
      ((if last then [graphPacketLastMark] else []) ++ graphPacketPairWord source target rest) cap graph [] [] archive []) =
    some (graphPacketCfg (some (.reverseCap last)) (graphPacketPairWord source target rest)
      cap graph [] [] (Sum.inl last::archive) []) := by
  cases last
  · cases source <;> apply graphPacketTransition <;> rfl
  · apply graphPacketTransition <;> rfl

private def graphPacketCopying (isCap last : Bool) (raw fixed saved scratch archive : List GraphPacketSymbol) :
    steinerUnaryForestGraphPacketsMachine.Cfg :=
  if isCap then graphPacketCfg (some (.copyCap last)) raw saved fixed scratch [] archive []
  else graphPacketCfg (some (.copyGraph last)) raw fixed saved scratch [] archive []

private def graphPacketCopied (isCap last : Bool) (raw fixed saved archive : List GraphPacketSymbol) :
    steinerUnaryForestGraphPacketsMachine.Cfg :=
  if isCap then graphPacketCfg (some (.source last)) raw saved fixed [] [] archive []
  else graphPacketCfg (some (.finishPacket last)) raw fixed saved [] [] archive []

private theorem graphPacketCopyStep (isCap last : Bool)
    (value : GraphPacketSymbol) (raw fixed saved scratch archive : List GraphPacketSymbol) :
    steinerUnaryForestGraphPacketsMachine.step (graphPacketCopying isCap last raw fixed saved (value::scratch) archive) =
      some (graphPacketCopying isCap last raw fixed (value::saved) scratch (value::archive)) := by
  cases isCap <;> apply graphPacketTransition <;> rfl

private theorem graphPacketCopyEnd (isCap last : Bool) (raw fixed saved archive : List GraphPacketSymbol) :
    steinerUnaryForestGraphPacketsMachine.step (graphPacketCopying isCap last raw fixed saved [] archive) =
      some (graphPacketCopied isCap last raw fixed saved archive) := by
  cases isCap <;> apply graphPacketTransition <;> rfl

private def graphPacketCopy (isCap last : Bool) (word raw fixed saved archive : List GraphPacketSymbol) :
    GraphPacketRun (graphPacketCopying isCap last raw fixed saved word archive)
      (graphPacketCopied isCap last raw fixed (word.reverse++saved) (word.reverse++archive)) (word.length+1) := by
  induction word generalizing saved archive with
  | nil =>
    simpa only [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add] using
      graphPacketStep (graphPacketCopyEnd isCap last raw fixed saved archive)
  | cons value word ih =>
    have one := graphPacketStep (graphPacketCopyStep isCap last value raw fixed saved word archive)
    have rest := ih (value::saved) (value::archive)
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,Nat.add_comm] using
      graphPacketThen one rest

private theorem graphPacketFinishStep (last : Bool) (raw cap graph archive : List GraphPacketSymbol) :
    steinerUnaryForestGraphPacketsMachine.step (graphPacketCfg (some (.finishPacket last)) raw cap graph [] [] archive []) =
      some (graphPacketCfg (some (if last then .clearCap else .next)) raw cap graph [] [] (graphPacketEnd::archive) []) := by
  cases last <;> apply graphPacketTransition <;> rfl

private def graphPacketClearing (isCap : Bool) (word fixed archive : List GraphPacketSymbol) :
    steinerUnaryForestGraphPacketsMachine.Cfg :=
  if isCap then graphPacketCfg (some .clearCap) [] word fixed [] [] archive []
  else graphPacketCfg (some .clearGraph) [] fixed word [] [] archive []

private def graphPacketCleared (isCap : Bool) (fixed archive : List GraphPacketSymbol) :
    steinerUnaryForestGraphPacketsMachine.Cfg :=
  if isCap then graphPacketCfg (some .clearGraph) [] [] fixed [] [] archive []
  else graphPacketCfg (some .output) [] fixed [] [] [] archive []

private theorem graphPacketClearStep (isCap : Bool) (value : GraphPacketSymbol) (word fixed archive : List GraphPacketSymbol) :
    steinerUnaryForestGraphPacketsMachine.step (graphPacketClearing isCap (value::word) fixed archive) =
      some (graphPacketClearing isCap word fixed archive) := by
  cases isCap <;> apply graphPacketTransition <;> rfl

private theorem graphPacketClearEnd (isCap : Bool) (fixed archive : List GraphPacketSymbol) :
    steinerUnaryForestGraphPacketsMachine.step (graphPacketClearing isCap [] fixed archive) =
      some (graphPacketCleared isCap fixed archive) := by
  cases isCap <;> apply graphPacketTransition <;> rfl

private def graphPacketClear (isCap : Bool) (word fixed archive : List GraphPacketSymbol) :
    GraphPacketRun (graphPacketClearing isCap word fixed archive) (graphPacketCleared isCap fixed archive) (word.length+1) := by
  induction word with
  | nil => exact graphPacketStep (graphPacketClearEnd isCap fixed archive)
  | cons value word ih =>
    have one := graphPacketStep (graphPacketClearStep isCap value word fixed archive)
    simpa only [List.length_cons,Nat.add_comm] using graphPacketThen one ih

private theorem graphPacketMoveCode (mode : GraphPacketMove) :
    graphPacketProgram (graphPacketMove mode).again = (graphPacketMove mode).code := by cases mode <;> rfl

private def graphPacketTransfer (mode : GraphPacketMove) (word tail : List GraphPacketSymbol)
    (tapes assembled : GraphPacketTapes)
    (shape : tapes (graphPacketSource mode) = word++tail)
    (allowed : ∀ value ∈ word, (graphPacketMove mode).accept (some value) = true)
    (stop : (graphPacketMove mode).accept tail.head? = false)
    (arrange : (graphPacketMove mode).afterTapes word tail tapes = assembled) :
    GraphPacketRun ⟨some (graphPacketFrom mode),none,tapes⟩ ⟨graphPacketAfter mode,none,assembled⟩ (word.length+1) := by
  have run := (graphPacketMove mode).run (graphPacketMoveCode mode) word tail tapes shape allowed stop
  rw [arrange] at run
  exact run

private def graphPacketTransferAll (mode : GraphPacketMove) (word : List GraphPacketSymbol)
    (tapes assembled : GraphPacketTapes)
    (shape : tapes (graphPacketSource mode) = word) (accept : (graphPacketMove mode).delimiter = none)
    (arrange : (graphPacketMove mode).afterTapes word [] tapes = assembled) :
    GraphPacketRun ⟨some (graphPacketFrom mode),none,tapes⟩ ⟨graphPacketAfter mode,none,assembled⟩ (word.length+1) := by
  have run := (graphPacketMove mode).runAll (graphPacketMoveCode mode) word tapes shape accept
  rw [arrange] at run
  exact run

private theorem graphPacketRawAccepted (mode : GraphPacketMove)
    (boundary : (graphPacketMove mode).delimiter = some graphPacketEnd) (word : List SteinerUnaryCappedRowsSymbol) :
    ∀ mark ∈ word.map graphPacketRaw, (graphPacketMove mode).accept (some mark) = true := by
  intro mark present
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp present
  simp [StackPrefixMove.accept,boundary,graphPacketRaw,graphPacketEnd]

private def graphPacketPrepare (cap graph : List SteinerUnaryCappedRowsSymbol) (raw : List GraphPacketSymbol) :
    let capWord := cap.map graphPacketRaw
    let graphWord := graph.map graphPacketRaw
    GraphPacketRun (graphPacketCfg (some .readCap) (capWord++graphPacketEnd::(graphWord++graphPacketEnd::raw)) [] [] [] [] [] [])
      (graphPacketCfg (some .next) raw capWord.reverse graphWord.reverse [] [] [] []) (cap.length+graph.length+2) := by
  let C := cap.map graphPacketRaw
  let G := graph.map graphPacketRaw
  let before := graphPacketTapes (C++graphPacketEnd::(G++graphPacketEnd::raw)) [] [] [] [] [] []
  let separated := graphPacketTapes (G++graphPacketEnd::raw) C.reverse [] [] [] [] []
  let held := graphPacketTapes raw C.reverse G.reverse [] [] [] []
  have saveCap : GraphPacketRun ⟨some .readCap,none,before⟩ ⟨some .readGraph,none,separated⟩ (C.length+1) := by
    refine graphPacketTransfer .readCap C (graphPacketEnd::(G++graphPacketEnd::raw)) before separated rfl
      (graphPacketRawAccepted .readCap rfl cap) rfl ?_
    funext slot
    fin_cases slot <;> first | rfl | exact List.append_nil _
  have saveGraph : GraphPacketRun ⟨some .readGraph,none,separated⟩ ⟨some .next,none,held⟩ (G.length+1) := by
    refine graphPacketTransfer .readGraph G (graphPacketEnd::raw) separated held rfl
      (graphPacketRawAccepted .readGraph rfl graph) rfl ?_
    funext slot
    fin_cases slot <;> first | rfl | exact List.append_nil _
  have fields := graphPacketThen saveCap saveGraph
  dsimp only [C,G] at fields
  simp only [List.length_map] at fields
  exact graphPacketWithin fields (by omega)

private def graphPacketParked (isCap last : Bool) (raw fixed word archive : List GraphPacketSymbol) :
    steinerUnaryForestGraphPacketsMachine.Cfg :=
  if isCap then graphPacketCfg (some (.reverseCap last)) raw word.reverse fixed [] [] archive []
  else graphPacketCfg (some (.reverseGraph last)) raw fixed word.reverse [] [] archive []

private def graphPacketRepeatWord (isCap last : Bool) (word raw fixed archive : List GraphPacketSymbol) :
    GraphPacketRun (graphPacketParked isCap last raw fixed word archive)
      (graphPacketCopied isCap last raw fixed word.reverse (word.reverse++archive)) (2*word.length+2) := by
  let mode := if isCap then GraphPacketMove.reverseCap last else .reverseGraph last
  let before := if isCap then graphPacketTapes raw word.reverse fixed [] [] archive []
    else graphPacketTapes raw fixed word.reverse [] [] archive []
  let scratch := if isCap then graphPacketTapes raw [] fixed word [] archive []
    else graphPacketTapes raw fixed [] word [] archive []
  have restore : GraphPacketRun (graphPacketParked isCap last raw fixed word archive)
      (graphPacketCopying isCap last raw fixed [] word archive) (word.reverse.length+1) := by
    have run := graphPacketTransferAll mode word.reverse before scratch
      (by cases isCap <;> rfl) (by cases isCap <;> rfl) (by
        cases isCap <;> funext slot <;> fin_cases slot <;> first | rfl |
          exact (List.append_nil _).trans (List.reverse_reverse _))
    cases isCap <;> exact run
  rw [List.length_reverse] at restore
  have duplicate := graphPacketCopy isCap last word raw fixed [] archive
  simp only [List.append_nil] at duplicate
  exact graphPacketWithin (graphPacketThen restore duplicate) (by omega)

private theorem graphPacketLayouts (source target : ℕ) (rows : List (ℕ × ℕ)) :
    (encodeSteinerUnaryArcRows ((source,target)::rows)).map graphPacketField =
      graphPacketPairWord source target ((encodeSteinerUnaryArcRows rows).map graphPacketField) := by
  rw [encodeSteinerUnaryArcRows_cons]
  simp only [graphPacketPairWord,graphPacketUnary,graphPacketTally,graphPacketFieldEnd,
    List.map_append,List.map_cons,List.map_replicate]

private theorem graphPacketPriorFields (source target : ℕ) :
    (encodeSteinerUnaryRoundPriorVector [target,source]).map graphPacketRaw =
      graphPacketUnary target ++ graphPacketFieldEnd :: (graphPacketUnary source ++ [graphPacketFieldEnd]) := by
  simp only [encodeSteinerUnaryRoundPriorVector,graphPacketUnary,graphPacketTally,graphPacketFieldEnd,graphPacketField,
    List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_replicate,List.map_cons,List.map_nil,List.append_assoc,
    List.append_nil,List.cons_append,List.nil_append]

private theorem graphPacketArchive (cap graph : List SteinerUnaryCappedRowsSymbol) (last : Bool)
    (source target : ℕ) (archive : List GraphPacketSymbol) :
    (graphPacketOne cap graph last (source,target)).reverse++archive =
      graphPacketEnd :: ((graph.map graphPacketRaw).reverse ++ graphPacketFieldEnd ::
        (graphPacketUnary source ++ graphPacketFieldEnd ::
          (graphPacketUnary target ++ (cap.map graphPacketRaw).reverse ++ Sum.inl last::archive))) := by
  simp only [graphPacketOne,List.map_append,List.reverse_cons,List.reverse_append,List.reverse_nil,List.cons_append,
    graphPacketPriorFields,graphPacketUnary,List.reverse_replicate,List.append_assoc,List.nil_append]

private def graphPacketEndpoints (last : Bool) (source target : ℕ) (rest cap graph archive : List GraphPacketSymbol) :
    GraphPacketRun (graphPacketCfg (some (.source last)) (graphPacketPairWord source target rest) cap graph [] [] archive [])
      (graphPacketCfg (some (.reverseGraph last)) rest cap graph [] []
        (graphPacketFieldEnd::(graphPacketUnary source++graphPacketFieldEnd::(graphPacketUnary target++archive))) [])
      (2*source+target+3) := by
  let U := graphPacketUnary source
  let V := graphPacketUnary target
  let before := graphPacketTapes (graphPacketPairWord source target rest) cap graph [] [] archive []
  let saved := graphPacketTapes (V++graphPacketFieldEnd::rest) cap graph [] U archive []
  let targetRead := graphPacketTapes rest cap graph [] U (graphPacketFieldEnd::(V++archive)) []
  let after := graphPacketTapes rest cap graph [] [] (graphPacketFieldEnd::(U++graphPacketFieldEnd::(V++archive))) []
  have sourceOK (value : GraphPacketSymbol) (present : value ∈ U) :
      (graphPacketMove (.source last)).accept (some value) = true := by
    obtain rfl := List.eq_of_mem_replicate present
    rfl
  have targetOK (value : GraphPacketSymbol) (present : value ∈ V) :
      (graphPacketMove (.target last)).accept (some value) = true := by
    obtain rfl := List.eq_of_mem_replicate present
    rfl
  have first : GraphPacketRun ⟨some (.source last),none,before⟩ ⟨some (.target last),none,saved⟩ (U.length+1) := by
    refine graphPacketTransfer (.source last) U (graphPacketFieldEnd::(V++graphPacketFieldEnd::rest)) before saved
      rfl sourceOK rfl ?_
    funext slot
    fin_cases slot <;> first | rfl |
      change U.reverse++[] = U
      simp only [U,graphPacketUnary,List.reverse_replicate,List.append_nil]
  have second : GraphPacketRun ⟨some (.target last),none,saved⟩ ⟨some (.savedSource last),none,targetRead⟩ (V.length+1) := by
    refine graphPacketTransfer (.target last) V (graphPacketFieldEnd::rest) saved targetRead rfl targetOK rfl ?_
    funext slot
    fin_cases slot <;> first | rfl |
      change graphPacketFieldEnd::(V.reverse++archive) = _
      rw [show V.reverse = V from List.reverse_replicate]
      rfl
  have third : GraphPacketRun ⟨some (.savedSource last),none,targetRead⟩ ⟨some (.reverseGraph last),none,after⟩ (U.length+1) := by
    refine graphPacketTransferAll (.savedSource last) U targetRead after rfl rfl ?_
    funext slot
    fin_cases slot <;> first | rfl |
      change graphPacketFieldEnd::(U.reverse++graphPacketFieldEnd::(V++archive)) = _
      rw [show U.reverse = U from List.reverse_replicate]
      rfl
  have run := graphPacketThen (graphPacketThen first second) third
  simp only [U,V,graphPacketUnary,List.length_replicate] at run
  exact graphPacketWithin run (by omega)

private def graphPacketRound (cap graph : List SteinerUnaryCappedRowsSymbol) (last : Bool)
    (source target : ℕ) (rest archive : List GraphPacketSymbol) :
    let C := (cap.map graphPacketRaw).reverse
    let G := (graph.map graphPacketRaw).reverse
    GraphPacketRun (graphPacketCfg (some .next)
        ((if last then [graphPacketLastMark] else [])++graphPacketPairWord source target rest) C G [] [] archive [])
      (graphPacketCfg (some (if last then .clearCap else .next)) rest C G [] []
        ((graphPacketOne cap graph last (source,target)).reverse++archive) [])
        (2*(cap.length+graph.length)+2*source+target+9) := by
  let capWord := cap.map graphPacketRaw
  let graphWord := graph.map graphPacketRaw
  let C := capWord.reverse
  let G := graphWord.reverse
  let fields := graphPacketPairWord source target rest
  let capArchive := C++Sum.inl last::archive
  let endpoints := graphPacketFieldEnd :: (graphPacketUnary source ++ graphPacketFieldEnd ::
    (graphPacketUnary target ++ capArchive))
  have next := graphPacketStep (graphPacketNextStep last source target rest C G archive)
  have emitCap := graphPacketRepeatWord true last capWord fields G (Sum.inl last::archive)
  have swapEndpoints := graphPacketEndpoints last source target rest C G capArchive
  have emitGraph := graphPacketRepeatWord false last graphWord rest C endpoints
  have mark := graphPacketStep (graphPacketFinishStep last rest C G (G++endpoints))
  have put := graphPacketThen (graphPacketThen (graphPacketThen (graphPacketThen next emitCap) swapEndpoints) emitGraph) mark
  have order : (graphPacketOne cap graph last (source,target)).reverse++archive = graphPacketEnd::(G++endpoints) := by
    rw [graphPacketArchive]
    simp only [G,C,capWord,graphWord,capArchive,endpoints,List.append_assoc]
  rw [order]
  dsimp only [capWord,graphWord] at put
  simp only [List.length_map] at put
  exact graphPacketWithin put (by omega)

private theorem graphPacketRowsNil (source target : ℕ) :
    graphPacketRows [] (source,target) = graphPacketLastMark :: graphPacketPairWord source target [] := by
  change graphPacketLastMark :: (encodeSteinerUnaryArcRows [(source,target)]).map graphPacketField = _
  rw [graphPacketLayouts]
  rfl

private theorem graphPacketRowsCons (source target : ℕ) (history : List (ℕ × ℕ)) (price : ℕ × ℕ) :
    graphPacketRows ((source,target)::history) price = graphPacketPairWord source target (graphPacketRows history price) := by
  unfold graphPacketRows
  rw [encodeSteinerUnaryArcRows_cons]
  simp only [graphPacketPairWord,graphPacketUnary,graphPacketTally,graphPacketFieldEnd,List.append_assoc,
    List.cons_append,List.map_append,List.map_cons,List.map_replicate]

private theorem graphPacketPairWordLength (source target : ℕ) (rest : List GraphPacketSymbol) :
    (graphPacketPairWord source target rest).length = source+target+rest.length+2 := by
  simp only [graphPacketPairWord,graphPacketUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem graphPacketEndWord_eq (cap graph : List SteinerUnaryCappedRowsSymbol)
    (history : List (ℕ × ℕ)) (price edge : ℕ × ℕ) :
    steinerUnaryForestGraphPacketsAnswer ⟨cap,graph,edge::history,price⟩ =
      graphPacketOne cap graph false edge ++ steinerUnaryForestGraphPacketsAnswer ⟨cap,graph,history,price⟩ := by
  simp only [steinerUnaryForestGraphPacketsAnswer,List.flatMap_cons,List.append_assoc]

private def graphPacketLoop (cap graph : List SteinerUnaryCappedRowsSymbol) (history : List (ℕ × ℕ)) (price : ℕ × ℕ)
    (archive : List GraphPacketSymbol) (X : ℕ)
    (fits : cap.length+graph.length+(graphPacketRows history price).length ≤ X) :
    let C := (cap.map graphPacketRaw).reverse
    let G := (graph.map graphPacketRaw).reverse
    GraphPacketRun (graphPacketCfg (some .next) (graphPacketRows history price) C G [] [] archive [])
      (graphPacketCfg (some .clearCap) [] C G [] []
        ((steinerUnaryForestGraphPacketsAnswer ⟨cap,graph,history,price⟩).reverse++archive) [])
      ((history.length+1)*(2*X+9)) := by
  induction history generalizing archive with
  | nil =>
    rcases price with ⟨source,target⟩
    rw [graphPacketRowsNil]
    have last := graphPacketRound cap graph true source target [] archive
    apply graphPacketWithin last
    rw [graphPacketRowsNil,List.length_cons,graphPacketPairWordLength,List.length_nil] at fits
    simp only [List.length_nil,Nat.zero_add,Nat.one_mul]
    omega
  | cons edge history ih =>
    rcases edge with ⟨source,target⟩
    let raw := graphPacketRows history price
    let packet := graphPacketOne cap graph false (source,target)
    let saved := packet.reverse++archive
    have shape : cap.length+graph.length+(source+target+raw.length+2) ≤ X := by
      rw [graphPacketRowsCons,graphPacketPairWordLength] at fits
      exact fits
    have small : cap.length+graph.length+raw.length ≤ X := by omega
    have first := graphPacketRound cap graph false source target raw archive
    have rest := ih saved small
    have order :
        (steinerUnaryForestGraphPacketsAnswer ⟨cap,graph,history,price⟩).reverse++saved =
          (steinerUnaryForestGraphPacketsAnswer ⟨cap,graph,(source,target)::history,price⟩).reverse++archive := by
      rw [graphPacketEndWord_eq,List.reverse_append,List.append_assoc]
    dsimp only at rest
    rw [order] at rest
    rw [graphPacketRowsCons]
    apply graphPacketWithin (graphPacketThen first rest)
    simp only [List.length_cons,Nat.succ_mul]
    omega

private def graphPacketEmit (word : List GraphPacketSymbol) :
    GraphPacketRun (graphPacketCfg (some .output) [] [] [] [] [] word.reverse [])
      (graphPacketCfg none [] [] [] [] [] [] word) (word.length+1) := by
  let before := graphPacketTapes [] [] [] [] [] word.reverse []
  let after := graphPacketTapes [] [] [] [] [] [] word
  have emit := graphPacketTransferAll .output word.reverse before after rfl rfl (by
    funext slot
    fin_cases slot <;> first | rfl | exact (List.append_nil _).trans (List.reverse_reverse _))
  rw [List.length_reverse] at emit
  exact emit

/-- Prepare the exact shared words and endpoint values for an original graph. -/
def steinerForestGraphPacketsOfGraph {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) : SteinerForestGraphPacketsInput :=
  ⟨encodeSteinerUnaryRoundCap n,encodeSteinerUnaryGraphHopCodes graph,
    history.map (fun e => (e.1.val,e.2.val)),(price.1.val,price.2.val)⟩

/-- The framed output is the exact packet stream accepted by the original-graph price machine. -/
theorem steinerUnaryForestGraphPacketsAnswer_graph {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) :
    steinerUnaryForestGraphPacketsAnswer (steinerForestGraphPacketsOfGraph graph history price) =
      encodeSteinerUnaryForestArcPrice graph history price := by
  simp only [steinerUnaryForestGraphPacketsAnswer,steinerForestGraphPacketsOfGraph,List.flatMap_map]
  rfl

private theorem graphPacketOneLength (cap graph : List SteinerUnaryCappedRowsSymbol) (last : Bool)
    (source target : ℕ) :
    (graphPacketOne cap graph last (source,target)).length = cap.length+graph.length+source+target+4 := by
  simp only [graphPacketOne,List.length_cons,List.length_append,List.length_map,List.length_nil,
    encodeSteinerUnaryRoundPriorVector_length,List.sum_cons,List.sum_nil,Nat.add_zero]
  omega

private theorem graphPacketAnswerLength (cap graph : List SteinerUnaryCappedRowsSymbol)
    (history : List (ℕ × ℕ)) (price : ℕ × ℕ) :
    (steinerUnaryForestGraphPacketsAnswer ⟨cap,graph,history,price⟩).length+1 =
      (graphPacketRows history price).length+(history.length+1)*(cap.length+graph.length+2) := by
  induction history with
  | nil =>
    rcases price with ⟨source,target⟩
    rw [graphPacketRowsNil,List.length_cons,graphPacketPairWordLength]
    simp only [steinerUnaryForestGraphPacketsAnswer,List.flatMap_nil,List.nil_append,List.length_nil,Nat.zero_add,
      Nat.one_mul,graphPacketOneLength]
    omega
  | cons pair history ih =>
    rcases pair with ⟨source,target⟩
    rw [graphPacketEndWord_eq,List.length_append,graphPacketOneLength,graphPacketRowsCons,graphPacketPairWordLength]
    simp only [List.length_cons]
    rw [Nat.succ_mul (history.length+1)]
    omega

private theorem graphPacketRowsCount (history : List (ℕ × ℕ)) (price : ℕ × ℕ) :
    history.length+1 ≤ (graphPacketRows history price).length := by
  induction history with
  | nil =>
    rcases price with ⟨source,target⟩
    rw [graphPacketRowsNil,List.length_cons]
    exact Nat.le_add_left _ _
  | cons pair history ih =>
    rcases pair with ⟨source,target⟩
    rw [graphPacketRowsCons,graphPacketPairWordLength]
    simp only [List.length_cons]
    omega

private theorem graphPacketInputLength (cap graph : List SteinerUnaryCappedRowsSymbol)
    (history : List (ℕ × ℕ)) (price : ℕ × ℕ) :
    (encodeSteinerUnaryForestGraphPackets ⟨cap,graph,history,price⟩).length =
      cap.length+graph.length+(graphPacketRows history price).length+2 := by
  simp only [encodeSteinerUnaryForestGraphPackets,List.length_append,List.length_map,List.length_cons]
  omega

/-- Sharing the original graph in the input gives a quadratic bound on the complete packed output. -/
theorem steinerUnaryForestGraphPacketsAnswer_length_le (input : SteinerForestGraphPacketsInput) :
    let X := (encodeSteinerUnaryForestGraphPackets input).length
    (steinerUnaryForestGraphPacketsAnswer input).length ≤ X^2+3*X := by
  rcases input with ⟨cap,graph,history,price⟩
  let X := (encodeSteinerUnaryForestGraphPackets ⟨cap,graph,history,price⟩).length
  change (steinerUnaryForestGraphPacketsAnswer ⟨cap,graph,history,price⟩).length ≤ X^2+3*X
  have size : X = _ := graphPacketInputLength cap graph history price
  have rowCount := graphPacketRowsCount history price
  have packets := graphPacketAnswerLength cap graph history price
  have shared : (history.length+1)*(cap.length+graph.length+2) ≤ X^2+2*X := calc
    _ ≤ X*(X+2) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  omega

private theorem graphPacketInit (word : List GraphPacketSymbol) :
    initList steinerUnaryForestGraphPacketsMachine word = graphPacketCfg (some .readCap) word [] [] [] [] [] [] := by
  apply graphPacketCfg_eq <;> rfl

private theorem graphPacketDone (word : List GraphPacketSymbol) :
    haltList steinerUnaryForestGraphPacketsMachine word = graphPacketCfg none [] [] [] [] [] [] word := by
  apply graphPacketCfg_eq <;> rfl

/-- The shared graph packet framer runs in quadratic time in the original supplied frame. -/
def steinerUnaryForestGraphPacketsMachine_run (input : SteinerForestGraphPacketsInput) :
    let word := encodeSteinerUnaryForestGraphPackets input
    TM2OutputsInTime steinerUnaryForestGraphPacketsMachine word (some (steinerUnaryForestGraphPacketsAnswer input))
      (3*word.length^2+14*word.length+5) := by
  rcases input with ⟨cap,graph,history,price⟩
  let X := (encodeSteinerUnaryForestGraphPackets ⟨cap,graph,history,price⟩).length
  let C := (cap.map graphPacketRaw).reverse
  let G := (graph.map graphPacketRaw).reverse
  let out := steinerUnaryForestGraphPacketsAnswer ⟨cap,graph,history,price⟩
  have fits : X = cap.length+graph.length+(graphPacketRows history price).length+2 :=
    graphPacketInputLength cap graph history price
  have prepare := graphPacketPrepare cap graph (graphPacketRows history price)
  have generate := graphPacketLoop cap graph history price [] X (by omega)
  dsimp only at generate
  rw [List.append_nil] at generate
  have clearCap := graphPacketClear true C G out.reverse
  have clearGraph := graphPacketClear false G [] out.reverse
  have cLength : C.length = cap.length := by simp only [C,List.length_reverse,List.length_map]
  have gLength : G.length = graph.length := by simp only [G,List.length_reverse,List.length_map]
  rw [cLength] at clearCap
  rw [gLength] at clearGraph
  have emit := graphPacketEmit out
  have run := graphPacketThen (graphPacketThen (graphPacketThen (graphPacketThen prepare generate) clearCap) clearGraph) emit
  change GraphPacketRun (initList _ _) (haltList _ _) _
  rw [graphPacketInit,graphPacketDone]
  apply graphPacketWithin run
  change cap.length+graph.length+2+(history.length+1)*(2*X+9)+(cap.length+1)+(graph.length+1)+(out.length+1)
    ≤ 3*X^2+14*X+5
  have rowCount := graphPacketRowsCount history price
  have cost : (history.length+1)*(2*X+9) ≤ 2*X^2+9*X := calc
    _ ≤ X*(2*X+9) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have size : out.length ≤ X^2+3*X := steinerUnaryForestGraphPacketsAnswer_length_le ⟨cap,graph,history,price⟩
  omega

/-- The ordered packets have a uniform quadratic transition polynomial. -/
noncomputable def steinerUnaryForestGraphPacketsMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestGraphPackets id steinerUnaryForestGraphPacketsAnswer where
  tm := steinerUnaryForestGraphPacketsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3*Polynomial.X^2+Polynomial.C 14*Polynomial.X+Polynomial.C 5
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X] using steinerUnaryForestGraphPacketsMachine_run input

/-- On the original graph, frame the exact native inputs to its history and price lookups. -/
def steinerUnaryForestGraphPacketsMachine_run_graph {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) :
    let word := encodeSteinerUnaryForestGraphPackets (steinerForestGraphPacketsOfGraph graph history price)
    TM2OutputsInTime steinerUnaryForestGraphPacketsMachine word
      (some (encodeSteinerUnaryForestArcPrice graph history price)) (3*word.length^2+14*word.length+5) := by
  simpa only [steinerUnaryForestGraphPacketsAnswer_graph] using
    steinerUnaryForestGraphPacketsMachine_run (steinerForestGraphPacketsOfGraph graph history price)

private theorem graphPacketTypedRowsLength {n : ℕ} (rows : List (Fin n × Fin n)) :
    (encodeSteinerUnaryArcRows (rows.map fun edge => (edge.1.val,edge.2.val))).length ≤ rows.length*(2*n+2) := by
  induction rows with
  | nil => simp [encodeSteinerUnaryArcRows,encodeSteinerUnaryEndpointValues]
  | cons edge rows ih =>
    have source := edge.1.isLt
    have target := edge.2.isLt
    simp only [List.map_cons,encodeSteinerUnaryArcRows_cons,List.length_append,List.length_cons,List.length_replicate]
    rw [Nat.succ_mul rows.length (2*n+2)]
    omega

/-- The native frame needs one copy of the original graph and only the numeric endpoint rows. -/
theorem encodeSteinerUnaryForestGraphPackets_graph_length_le {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) :
    (encodeSteinerUnaryForestGraphPackets (steinerForestGraphPacketsOfGraph graph history price)).length ≤
      (encodeSteinerUnaryGraphHopCodes graph).length+n+(history.length+1)*(2*n+2)+4 := by
  have cap : (encodeSteinerUnaryRoundCap n).length = n+1 := by
    simp [encodeSteinerUnaryRoundCap]
  have earlier := graphPacketTypedRowsLength history
  have last := graphPacketTypedRowsLength [price]
  simp only [List.length_singleton,Nat.one_mul,List.map_singleton] at last
  rw [steinerForestGraphPacketsOfGraph,graphPacketInputLength,cap]
  simp only [graphPacketRows,List.length_map,List.length_append,List.length_cons]
  rw [Nat.succ_mul history.length (2*n+2)]
  omega

end OnlineReachabilityPreservers
