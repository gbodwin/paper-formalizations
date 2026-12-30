import OnlineReachabilityPreservers.SteinerUnaryCutArcMachine
import OnlineReachabilityPreservers.SteinerUnaryResidualGraphMachine

/-! Scan an original arc list and retain its outgoing cut for the supplied residual graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Keep every outgoing-cut occurrence in the supplied original arc order. -/
def steinerResidualCutArcRows {n : ℕ} (arcs residual : List (Fin n × Fin n)) (source : Fin n) : List (Fin n × Fin n) :=
  arcs.filter (steinerCutArcDecision residual source)

theorem steinerResidualCutArcRows_toFinset {n : ℕ} (arcs residual : List (Fin n × Fin n)) (source : Fin n) :
    (steinerResidualCutArcRows arcs residual source).toFinset = outgoingCut arcs.toFinset (reaches (reverseArcs residual.toFinset) source) := by
  ext e
  simp only [steinerResidualCutArcRows,List.mem_toFinset,List.mem_filter,steinerCutArcDecision_spec,outgoingCut,
    Finset.mem_filter,mem_reaches,reach_reverseArcs]

/-- The source selector agrees with the complete metered residual cut list. -/
theorem steinerResidualCutArcRows_binary {n : ℕ} (arcs residual : List (Fin n × Fin n)) (source : Fin n)
    (code : Fin n → List Bool) (injective : Function.Injective code) (width : ℕ) (bounded : ∀ v, (code v).length ≤ width) :
    (binaryResidualCutWithWork (binaryEncodeArcs code arcs) (binaryEncodeArcs code residual) (code source) n).1 =
      binaryEncodeArcs code (steinerResidualCutArcRows arcs residual source) := by
  have exactCut := (binaryResidualCutWithWork_spec code injective width bounded arcs residual source n).1
  rw [exactCut]
  apply congrArg (binaryEncodeArcs code)
  unfold steinerResidualCutArcRows
  apply congrArg (fun predicate => arcs.filter predicate)
  funext e
  have side (v : Fin n) : v ∈ reachIn (reverseArcs residual.toFinset) source n ↔ Reach residual.toFinset source v := by
    have rooted : v ∈ reaches (reverseArcs residual.toFinset) source ↔ Reach residual.toFinset source v :=
      mem_reaches.trans reach_reverseArcs
    simpa only [reaches,Fintype.card_fin] using rooted
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,steinerCutArcDecision_spec,side,side]

/-- The same ordered cut is obtained from the signed flow table's residual graph. -/
theorem steinerFlowCutArcRows_binary {n : ℕ} (arcs : List (Fin n × Fin n)) (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source : Fin n) (code : Fin n → List Bool) (injective : Function.Injective code) (width : ℕ) (bounded : ∀ v, (code v).length ≤ width) :
    (binaryFlowCutWithWork (binaryEncodeArcs code arcs) (binaryEncodeCapacityFlowRows code rows) (code source) n).1 =
      binaryEncodeArcs code (steinerResidualCutArcRows arcs (steinerResidualArcRows rows) source) := by
  change (binaryResidualCutWithWork (binaryEncodeArcs code arcs)
    (binaryResidualRowsWithWork (binaryEncodeCapacityFlowRows code rows)).1 (code source) n).1 = _
  rw [← steinerResidualArcRows_binary code rows]
  exact steinerResidualCutArcRows_binary arcs (steinerResidualArcRows rows) source code injective width bounded

private abbrev CutRowsSymbol := SteinerGraphSeedStartSymbol
private abbrev CutRowsChild := steinerUnaryCutArcMachine
private instance : Fintype CutRowsChild.Λ := CutRowsChild.ΛFin
private instance : Fintype CutRowsChild.σ := CutRowsChild.σFin

private def cutRowsTally : CutRowsSymbol := steinerGraphSeedWordSymbol (some true)
private def cutRowsEnd : CutRowsSymbol := steinerGraphSeedWordSymbol none
private def cutRowsDelimiter : CutRowsSymbol := Sum.inl ()
private def cutRowsKey (value : ℕ) : List CutRowsSymbol := List.replicate value cutRowsTally++[cutRowsEnd]
private def cutRowsGraph {n : ℕ} (residual : List (Fin n × Fin n)) : List CutRowsSymbol :=
  (encodeSteinerUnaryGraphHopCodes residual).map (Sum.inr ∘ Sum.inr)
private def cutRowsShared {n : ℕ} (residual : List (Fin n × Fin n)) (source : Fin n) : List CutRowsSymbol :=
  cutRowsKey source.val++cutRowsGraph residual

/-- The native stream consists of two unary endpoint words per original row. -/
def encodeSteinerUnaryCutRowStream {n : ℕ} (arcs : List (Fin n × Fin n)) : List CutRowsSymbol :=
  (encodeSteinerUnaryArcRows (arcs.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol

/-- The source and residual graph are followed by the separated original arc stream. -/
def encodeSteinerUnaryCutRows {n : ℕ} (arcs residual : List (Fin n × Fin n)) (source : Fin n) : List CutRowsSymbol :=
  cutRowsShared residual source++cutRowsDelimiter::encodeSteinerUnaryCutRowStream arcs

def steinerUnaryCutRowsAnswer {n : ℕ} (arcs residual : List (Fin n × Fin n)) (source : Fin n) : List CutRowsSymbol :=
  encodeSteinerUnaryCutRowStream (steinerResidualCutArcRows arcs residual source)

private theorem cutRowsStreamCons {n : ℕ} (e : Fin n × Fin n) (arcs : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (e::arcs) =
      cutRowsKey e.1.val++(cutRowsKey e.2.val++encodeSteinerUnaryCutRowStream arcs) := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,List.map_append,
    List.map_replicate,cutRowsKey,cutRowsTally,cutRowsEnd,List.append_assoc,List.singleton_append]

private theorem cutRowsQuery {n : ℕ} (residual : List (Fin n × Fin n)) (source : Fin n) (e : Fin n × Fin n) :
    encodeSteinerUnaryCutArc residual source e = cutRowsKey e.1.val++(cutRowsKey e.2.val++cutRowsShared residual source) := rfl

private inductive CutRowsMove where
  | copyShared | restoreShared | copyKeys | filterRow (keep : Bool) | clearShared | finish
  deriving DecidableEq, Fintype

private inductive CutRowsLabel where
  | archive | key (head : Bool) | move (part : CutRowsMove) | inspect
  | child (label : CutRowsChild.Λ)
  deriving Fintype

private inductive CutRowsPort where
  | input | query | answer | shared | copy | keys | row | output
  deriving DecidableEq

private def cutRowsSlot : CutRowsPort → Fin 40
  | .input => 34
  | .query => 5
  | .answer => 0
  | .shared => 35
  | .copy => 36
  | .keys => 37
  | .row => 38
  | .output => 39

private abbrev CutRowsRegister := Option CutRowsSymbol × CutRowsChild.σ
private abbrev CutRowsCode := StackMachineTag.Program (Fin 40) CutRowsSymbol CutRowsLabel CutRowsRegister

private def cutRowsInitial : CutRowsRegister := (none,CutRowsChild.initialState)
private def cutRowsNext (label : CutRowsLabel) : CutRowsCode := load (fun _ => cutRowsInitial) (goto fun _ => label)
private def cutRowsStop : CutRowsCode := load (fun _ => cutRowsInitial) halt
private def cutRowsPop (port : CutRowsPort) (rest : CutRowsCode) : CutRowsCode :=
  pop (cutRowsSlot port) (fun _ word => (word,CutRowsChild.initialState)) rest

private def cutRowsKeep (ports : List CutRowsPort) (rest : CutRowsCode) : CutRowsCode :=
  ports.foldr (fun port code => push (cutRowsSlot port) (fun r => r.1.getD cutRowsEnd) code) rest

private def cutRowsChildStart : CutRowsLabel := .child CutRowsChild.main

private def cutRowsMoveFrom : CutRowsMove → CutRowsPort
  | .copyShared | .clearShared => .shared
  | .restoreShared => .copy
  | .copyKeys => .keys
  | .filterRow _ => .row
  | .finish => .output

private def cutRowsMoveTo : CutRowsMove → List CutRowsPort
  | .copyShared => [.query,.copy]
  | .restoreShared => [.shared]
  | .copyKeys => [.query,.row]
  | .filterRow true => [.output]
  | .filterRow false | .clearShared => []
  | .finish => [.answer]

private def cutRowsMoveNext : CutRowsMove → Option CutRowsLabel
  | .copyShared => some (.move .restoreShared)
  | .restoreShared => some (.move .copyKeys)
  | .copyKeys => some cutRowsChildStart
  | .filterRow _ => some (.key false)
  | .clearShared => some (.move .finish)
  | .finish => none

private def cutRowsMoveEnd (part : CutRowsMove) : CutRowsCode :=
  (cutRowsMoveNext part).elim cutRowsStop cutRowsNext

private def cutRowsChildTag :
    StackMachineTag CutRowsSymbol CutRowsSymbol CutRowsChild.Λ CutRowsLabel CutRowsChild.σ CutRowsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister r := r.2
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def cutRowsChildSlots : Fin 34 ↪ Fin 40 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 40 → ℕ) same)

private def cutRowsChildCode : CutRowsLabel →
    StackMachineTag.Program (Fin 34) CutRowsSymbol CutRowsLabel CutRowsRegister
  | .child label => cutRowsChildTag.returningStatement .inspect (CutRowsChild.m label)
  | _ => halt

private def cutRowsAfterKey (head : Bool) : CutRowsLabel := if head then .move .copyShared else .key true

private def cutRowsProgram : CutRowsLabel → CutRowsCode
  | .archive => cutRowsPop .input <|
      branch (fun r => decide (r.1 = some cutRowsDelimiter)) (cutRowsNext (.key false))
        (cutRowsKeep [.shared] (cutRowsNext .archive))
  | .key head => cutRowsPop .input <|
      branch (fun r => r.1.isSome)
        (cutRowsKeep [.keys] <| branch (fun r => decide (r.1 = some cutRowsEnd))
          (cutRowsNext (cutRowsAfterKey head)) (cutRowsNext (.key head)))
        (cutRowsNext (.move .clearShared))
  | .move part => cutRowsPop (cutRowsMoveFrom part) <|
      branch (fun r => r.1.isSome) (cutRowsKeep (cutRowsMoveTo part) (cutRowsNext (.move part))) (cutRowsMoveEnd part)
  | .inspect => cutRowsPop .answer <|
      branch (fun r => decide (r.1 = some cutRowsTally)) (cutRowsNext (.move (.filterRow true))) (cutRowsNext (.move (.filterRow false)))
  | .child label => StackIndexEmbedding.statement cutRowsChildSlots (cutRowsChildCode (.child label))

/-- Test every original arc against the same saved residual graph and source. -/
abbrev steinerUnaryCutRowsMachine : FinTM2 where
  K := Fin 40
  k₀ := 34
  k₁ := 0
  Γ _ := CutRowsSymbol
  Λ := CutRowsLabel
  main := .archive
  σ := CutRowsRegister
  initialState := cutRowsInitial
  m := cutRowsProgram

@[ext]
private structure CutRowsWords where
  input : List CutRowsSymbol := []
  query : List CutRowsSymbol := []
  answer : List CutRowsSymbol := []
  shared : List CutRowsSymbol := []
  copy : List CutRowsSymbol := []
  keys : List CutRowsSymbol := []
  row : List CutRowsSymbol := []
  output : List CutRowsSymbol := []

private def cutRowsGet (words : CutRowsWords) : CutRowsPort → List CutRowsSymbol
  | .input => words.input
  | .query => words.query
  | .answer => words.answer
  | .shared => words.shared
  | .copy => words.copy
  | .keys => words.keys
  | .row => words.row
  | .output => words.output

private def cutRowsPut (words : CutRowsWords) (port : CutRowsPort) (word : List CutRowsSymbol) : CutRowsWords :=
  match port with
  | .input => {words with input := word}
  | .query => {words with query := word}
  | .answer => {words with answer := word}
  | .shared => {words with shared := word}
  | .copy => {words with copy := word}
  | .keys => {words with keys := word}
  | .row => {words with row := word}
  | .output => {words with output := word}

private def cutRowsTapes (words : CutRowsWords) (i : Fin 40) : List CutRowsSymbol :=
  if i = 34 then words.input else if i = 5 then words.query else if i = 0 then words.answer
  else if i = 35 then words.shared else if i = 36 then words.copy else if i = 37 then words.keys
  else if i = 38 then words.row else if i = 39 then words.output else []

private def cutRowsCfg (label : Option CutRowsLabel) (words : CutRowsWords) : steinerUnaryCutRowsMachine.Cfg :=
  ⟨label,cutRowsInitial,cutRowsTapes words⟩

private abbrev CutRowsRun (a b : steinerUnaryCutRowsMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryCutRowsMachine.step a (some b) time

private def cutRowsOne {a b : steinerUnaryCutRowsMachine.Cfg}
    (step : steinerUnaryCutRowsMachine.step a = some b) : CutRowsRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def cutRowsThen {a b c : steinerUnaryCutRowsMachine.Cfg} {x y : ℕ}
    (first : CutRowsRun a b x) (second : CutRowsRun b c y) : CutRowsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def cutRowsWithin {a b : steinerUnaryCutRowsMachine.Cfg} {x y : ℕ}
    (run : CutRowsRun a b x) (fits : x ≤ y) : CutRowsRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem cutRowsRead (words : CutRowsWords) (port : CutRowsPort) :
    cutRowsTapes words (cutRowsSlot port) = cutRowsGet words port := by
  cases port <;> rfl

private theorem cutRowsWrite (words : CutRowsWords) (port : CutRowsPort) (data : List CutRowsSymbol) :
    Function.update (cutRowsTapes words) (cutRowsSlot port) data =
      cutRowsTapes (cutRowsPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem cutRowsGetPut (words : CutRowsWords) (port read : CutRowsPort) (data : List CutRowsSymbol) :
    cutRowsGet (cutRowsPut words port data) read = if read = port then data else cutRowsGet words read := by
  cases port <;> cases read <;> rfl

private theorem cutRowsPutPut (words : CutRowsWords) (port : CutRowsPort)
    (first second : List CutRowsSymbol) :
    cutRowsPut (cutRowsPut words port first) port second = cutRowsPut words port second := by
  cases port <;> rfl

private theorem cutRowsWordsEq {a b : CutRowsWords} (equal : ∀ port, cutRowsGet a port = cutRowsGet b port) :
    a = b :=
  CutRowsWords.ext (equal .input) (equal .query) (equal .answer) (equal .shared) (equal .copy) (equal .keys) (equal .row) (equal .output)

private def cutRowsPrepend (ports : List CutRowsPort) (data : List CutRowsSymbol)
    (words : CutRowsWords) : CutRowsWords :=
  ports.foldl (fun ws port => cutRowsPut ws port (data++cutRowsGet ws port)) words

private theorem cutRowsPrependRead (ports : List CutRowsPort) (unique : ports.Nodup)
    (data : List CutRowsSymbol) (words : CutRowsWords) (port : CutRowsPort) :
    cutRowsGet (cutRowsPrepend ports data words) port =
      if port ∈ ports then data++cutRowsGet words port else cutRowsGet words port := by
  induction ports generalizing words with
  | nil => simp [cutRowsPrepend]
  | cons first rest ih =>
    let next := cutRowsPut words first (data++cutRowsGet words first)
    have separate := List.nodup_cons.mp unique
    change cutRowsGet (cutRowsPrepend rest data next) port =
      if port ∈ first::rest then data++cutRowsGet words port else cutRowsGet words port
    rw [ih separate.2,cutRowsGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem cutRowsPrependEmpty (ports : List CutRowsPort) (unique : ports.Nodup) (words : CutRowsWords) :
    cutRowsPrepend ports [] words = words := by
  apply cutRowsWordsEq
  intro port
  simp only [cutRowsPrependRead ports unique,List.nil_append,ite_self]

private theorem cutRowsPrependAppend (ports : List CutRowsPort) (unique : ports.Nodup)
    (first second : List CutRowsSymbol) (words : CutRowsWords) :
    cutRowsPrepend ports first (cutRowsPrepend ports second words) = cutRowsPrepend ports (first++second) words := by
  apply cutRowsWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [cutRowsPrependRead ports unique,present,List.append_assoc]

private theorem cutRowsPrependWrite (ports : List CutRowsPort) (unique : ports.Nodup)
    (part : CutRowsPort) (apart : part ∉ ports) (prefixWord data : List CutRowsSymbol) (words : CutRowsWords) :
    cutRowsPrepend ports prefixWord (cutRowsPut words part data) =
      cutRowsPut (cutRowsPrepend ports prefixWord words) part data := by
  apply cutRowsWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [cutRowsPrependRead ports unique,cutRowsGetPut,apart]
  · simp [cutRowsPrependRead ports unique,cutRowsGetPut,same]

private theorem cutRowsKeepStepAux (ports : List CutRowsPort) (symbol : CutRowsSymbol)
    (rest : CutRowsCode) (words : CutRowsWords) :
    TM2.stepAux (cutRowsKeep ports rest)
        (some symbol,CutRowsChild.initialState)
        (cutRowsTapes words) =
      TM2.stepAux rest
        (some symbol,CutRowsChild.initialState)
        (cutRowsTapes (cutRowsPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (cutRowsKeep ports rest) _ (Function.update (cutRowsTapes words) (cutRowsSlot port)
        (symbol::cutRowsTapes words (cutRowsSlot port))) = _
    rw [cutRowsRead,cutRowsWrite]
    exact ih _

private theorem cutRowsMoveUnique (part : CutRowsMove) : (cutRowsMoveTo part).Nodup := by
  cases part <;> decide +revert

private theorem cutRowsMoveApart (part : CutRowsMove) : cutRowsMoveFrom part ∉ cutRowsMoveTo part := by
  cases part <;> decide +revert

private theorem cutRowsMoveOne (part : CutRowsMove) (symbol : CutRowsSymbol) (tail : List CutRowsSymbol)
    (words : CutRowsWords) :
    steinerUnaryCutRowsMachine.step
      (cutRowsCfg (some (.move part)) (cutRowsPut words (cutRowsMoveFrom part) (symbol::tail))) =
      some (cutRowsCfg (some (.move part))
        (cutRowsPut (cutRowsPrepend (cutRowsMoveTo part) [symbol] words) (cutRowsMoveFrom part) tail)) := by
  change some (TM2.stepAux (cutRowsProgram (.move part)) cutRowsInitial
    (cutRowsTapes (cutRowsPut words (cutRowsMoveFrom part) (symbol::tail)))) = _
  simp only [cutRowsProgram,cutRowsPop,TM2.stepAux,cutRowsRead,cutRowsGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,cutRowsWrite,cutRowsPutPut]
  rw [cutRowsKeepStepAux,cutRowsPrependWrite _ (cutRowsMoveUnique part) _ (cutRowsMoveApart part)]
  rfl

private theorem cutRowsMoveLast (part : CutRowsMove) (words : CutRowsWords) :
    steinerUnaryCutRowsMachine.step
      (cutRowsCfg (some (.move part)) (cutRowsPut words (cutRowsMoveFrom part) [])) =
      some (cutRowsCfg (cutRowsMoveNext part) (cutRowsPut words (cutRowsMoveFrom part) [])) := by
  change some (TM2.stepAux (cutRowsProgram (.move part)) cutRowsInitial
    (cutRowsTapes (cutRowsPut words (cutRowsMoveFrom part) []))) = _
  simp only [cutRowsProgram,cutRowsPop,TM2.stepAux,cutRowsRead,cutRowsGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,cutRowsWrite,cutRowsPutPut,cutRowsMoveEnd]
  cases cutRowsMoveNext part <;> rfl

private def cutRowsMove (part : CutRowsMove) (word : List CutRowsSymbol) (words : CutRowsWords) :
    CutRowsRun (cutRowsCfg (some (.move part)) (cutRowsPut words (cutRowsMoveFrom part) word))
      (cutRowsCfg (cutRowsMoveNext part) (cutRowsPut
        (cutRowsPrepend (cutRowsMoveTo part) word.reverse words) (cutRowsMoveFrom part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,cutRowsPrependEmpty _ (cutRowsMoveUnique part)]
    exact cutRowsOne (cutRowsMoveLast part words)
  | cons symbol word ih =>
    have first := cutRowsOne (cutRowsMoveOne part symbol word words)
    have all := cutRowsThen first (ih (cutRowsPrepend (cutRowsMoveTo part) [symbol] words))
    rw [cutRowsPrependAppend _ (cutRowsMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem cutRowsKeyStep (source last : Bool) (word : List CutRowsSymbol) (words : CutRowsWords) :
    let symbol := if last then cutRowsEnd else cutRowsTally
    steinerUnaryCutRowsMachine.step (cutRowsCfg (some (.key source)) {words with input := symbol::word}) =
      some (cutRowsCfg (some (if last then cutRowsAfterKey source else .key source))
        {words with input := word,keys := symbol::words.keys}) := by
  cases last with
  | false =>
    change some (⟨some (.key source),cutRowsInitial,Function.update (Function.update
      (cutRowsTapes {words with input := cutRowsTally::word}) (cutRowsSlot .input) word)
      (cutRowsSlot .keys) (cutRowsTally::words.keys)⟩ : steinerUnaryCutRowsMachine.Cfg) = _
    rw [cutRowsWrite,cutRowsWrite]
    rfl
  | true =>
    change some (⟨some (cutRowsAfterKey source),cutRowsInitial,Function.update (Function.update
      (cutRowsTapes {words with input := cutRowsEnd::word}) (cutRowsSlot .input) word)
      (cutRowsSlot .keys) (cutRowsEnd::words.keys)⟩ : steinerUnaryCutRowsMachine.Cfg) = _
    rw [cutRowsWrite,cutRowsWrite]
    rfl

private theorem cutRowsKeySucc (value : ℕ) : cutRowsKey (value+1) = cutRowsTally::cutRowsKey value := by
  simp only [cutRowsKey,List.replicate_succ,List.cons_append]

private theorem cutRowsKeyLength (value : ℕ) : (cutRowsKey value).length = value+1 := by
  simp only [cutRowsKey,List.length_append,List.length_replicate,List.length_singleton]

private def cutRowsReadKey (source : Bool) (value : ℕ) (word : List CutRowsSymbol) (words : CutRowsWords) :
    CutRowsRun (cutRowsCfg (some (.key source)) {words with input := cutRowsKey value++word})
      (cutRowsCfg (some (cutRowsAfterKey source))
        {words with input := word,keys := (cutRowsKey value).reverse++words.keys}) (value+1) := by
  induction value generalizing words with
  | zero => exact cutRowsOne (cutRowsKeyStep source true word words)
  | succ value ih =>
    have first := cutRowsOne (cutRowsKeyStep source false (cutRowsKey value++word) words)
    have tail := ih {words with keys := cutRowsTally::words.keys}
    have all := cutRowsThen first tail
    simpa only [cutRowsKeySucc,Bool.false_eq_true,ite_false,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append,Nat.add_comm] using all

private theorem cutRowsInit (word : List CutRowsSymbol) :
    initList steinerUnaryCutRowsMachine word = cutRowsCfg (some .archive) {input := word} := by
  apply congrArg (fun stk : Fin 40 → List CutRowsSymbol =>
    (⟨some .archive,cutRowsInitial,stk⟩ : steinerUnaryCutRowsMachine.Cfg))
  funext i
  simp [steinerUnaryCutRowsMachine,cutRowsTapes]

private theorem cutRowsHalt (word : List CutRowsSymbol) :
    haltList steinerUnaryCutRowsMachine word = cutRowsCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 40 → List CutRowsSymbol =>
    (⟨none,cutRowsInitial,stk⟩ : steinerUnaryCutRowsMachine.Cfg))
  funext i
  by_cases out : i = 0
  · subst i; rfl
  · simp [steinerUnaryCutRowsMachine,cutRowsTapes,out]

private theorem cutRowsArchiveMore (symbol : CutRowsSymbol) (ordinary : symbol ≠ cutRowsDelimiter)
    (rest : List CutRowsSymbol) (words : CutRowsWords) :
    steinerUnaryCutRowsMachine.step (cutRowsCfg (some .archive) {words with input := symbol::rest}) =
      some (cutRowsCfg (some .archive) {words with input := rest,shared := symbol::words.shared}) := by
  change some (TM2.stepAux (cutRowsProgram .archive) cutRowsInitial (cutRowsTapes {words with input := symbol::rest})) = _
  simp only [cutRowsProgram,cutRowsPop,TM2.stepAux,cutRowsRead,cutRowsGet,List.head?_cons,List.tail_cons,
    Option.some.injEq,ordinary,decide_false,Bool.cond_false,cutRowsWrite,cutRowsKeep,List.foldr_cons,List.foldr_nil,
    Option.getD_some]
  rfl

private theorem cutRowsArchiveEnd (rest : List CutRowsSymbol) (words : CutRowsWords) :
    steinerUnaryCutRowsMachine.step (cutRowsCfg (some .archive) {words with input := cutRowsDelimiter::rest}) =
      some (cutRowsCfg (some (.key false)) {words with input := rest}) := by
  change some (⟨some (.key false),cutRowsInitial,Function.update
    (cutRowsTapes {words with input := cutRowsDelimiter::rest}) (cutRowsSlot .input) rest⟩ : steinerUnaryCutRowsMachine.Cfg) = _
  rw [cutRowsWrite]
  rfl

private def cutRowsArchive (shared rest : List CutRowsSymbol) (safe : cutRowsDelimiter ∉ shared) (words : CutRowsWords) :
    CutRowsRun (cutRowsCfg (some .archive) {words with input := shared++cutRowsDelimiter::rest})
      (cutRowsCfg (some (.key false)) {words with input := rest,shared := shared.reverse++words.shared}) (shared.length+1) := by
  induction shared generalizing words with
  | nil => exact cutRowsOne (cutRowsArchiveEnd rest words)
  | cons symbol shared ih =>
    have ordinary : symbol ≠ cutRowsDelimiter := fun eq => safe (eq ▸ List.mem_cons_self)
    have remaining : cutRowsDelimiter ∉ shared := fun inside => safe (List.mem_cons_of_mem _ inside)
    have step := cutRowsOne (cutRowsArchiveMore symbol ordinary (shared++cutRowsDelimiter::rest) words)
    have tail := ih remaining {words with shared := symbol::words.shared}
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm] using cutRowsThen step tail

private theorem cutRowsSharedSafe {n : ℕ} (residual : List (Fin n × Fin n)) (source : Fin n) :
    cutRowsDelimiter ∉ cutRowsShared residual source := by
  simp only [cutRowsShared,List.mem_append,not_or]
  constructor
  · simp [cutRowsKey,cutRowsTally,cutRowsEnd,cutRowsDelimiter,steinerGraphSeedWordSymbol]
  · intro present
    obtain ⟨_,_,different⟩ := List.mem_map.mp present
    cases different

private theorem cutRowsReadDone (words : CutRowsWords) :
    steinerUnaryCutRowsMachine.step (cutRowsCfg (some (.key false)) {words with input := []}) =
      some (cutRowsCfg (some (.move .clearShared)) {words with input := []}) := by
  change some (⟨some (.move .clearShared),cutRowsInitial,Function.update
    (cutRowsTapes {words with input := []}) (cutRowsSlot .input) []⟩ : steinerUnaryCutRowsMachine.Cfg) = _
  rw [cutRowsWrite]
  rfl

private theorem cutRowsInspect (keep : Bool) (words : CutRowsWords) :
    steinerUnaryCutRowsMachine.step
      (cutRowsCfg (some .inspect) {words with answer := [steinerGraphSeedWordSymbol (some keep)]}) =
      some (cutRowsCfg (some (.move (.filterRow keep))) {words with answer := []}) := by
  cases keep <;>
    change some (⟨some (.move _),cutRowsInitial,Function.update (cutRowsTapes {words with answer := _})
      (cutRowsSlot .answer) []⟩ : steinerUnaryCutRowsMachine.Cfg) = _ <;>
    rw [cutRowsWrite] <;> rfl

private def cutRowsReady (rows shared acc : List CutRowsSymbol) : CutRowsWords :=
  {input := rows,shared := shared.reverse,output := acc}

private def cutRowsRowKeys (tail head : ℕ) (rows shared acc : List CutRowsSymbol) :
    let T := cutRowsKey tail
    let H := cutRowsKey head
    CutRowsRun (cutRowsCfg (some (.key false)) (cutRowsReady (T++(H++rows)) shared acc))
      (cutRowsCfg (some (.move .copyShared)) {cutRowsReady rows shared acc with keys := (T++H).reverse})
      (T.length+H.length) := by
  let T := cutRowsKey tail
  let H := cutRowsKey head
  have readTail := cutRowsReadKey false tail (H++rows) (cutRowsReady [] shared acc)
  have readHead := cutRowsReadKey true head rows {cutRowsReady [] shared acc with keys := T.reverse}
  simp only [cutRowsReady,cutRowsAfterKey,Bool.false_eq_true,ite_false,ite_true,List.append_nil] at readTail readHead
  have all := cutRowsThen readTail readHead
  change CutRowsRun (cutRowsCfg (some (.key false)) (cutRowsReady (T++(H++rows)) shared acc))
    (cutRowsCfg (some (.move .copyShared)) {cutRowsReady rows shared acc with keys := (T++H).reverse}) _
  rw [List.reverse_append]
  simpa only [cutRowsReady,T,H,cutRowsKeyLength] using all

private def cutRowsPack (keys rest shared acc : List CutRowsSymbol) :
    CutRowsRun (cutRowsCfg (some (.move .copyShared)) {cutRowsReady rest shared acc with keys := keys.reverse})
      (cutRowsCfg (some cutRowsChildStart) {cutRowsReady rest shared acc with query := keys++shared,row := keys})
      (2*shared.length+keys.length+3) := by
  let saved : CutRowsWords := {input := rest,output := acc}
  have copyShared := cutRowsMove .copyShared shared.reverse {saved with keys := keys.reverse}
  have restore := cutRowsMove .restoreShared shared {saved with query := shared,keys := keys.reverse}
  have copyKeys := cutRowsMove .copyKeys keys.reverse {saved with query := shared,shared := shared.reverse}
  simp only [cutRowsMoveFrom,cutRowsMoveTo,cutRowsMoveNext,cutRowsPrepend,cutRowsPut,cutRowsGet,List.foldl_cons,
    List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse,saved] at copyShared restore copyKeys
  apply cutRowsWithin (cutRowsThen (cutRowsThen copyShared restore) copyKeys)
  omega

private def cutRowsSave (keep : Bool) (keys rest shared acc : List CutRowsSymbol) :
    CutRowsRun (cutRowsCfg (some (.move (.filterRow keep))) {cutRowsReady rest shared acc with row := keys})
      (cutRowsCfg (some (.key false)) (cutRowsReady rest shared (if keep then keys.reverse++acc else acc))) (keys.length+1) := by
  have run := cutRowsMove (.filterRow keep) keys (cutRowsReady rest shared acc)
  cases keep <;>
    simpa only [cutRowsReady,cutRowsMoveFrom,cutRowsMoveTo,cutRowsMoveNext,cutRowsPut,cutRowsGet,cutRowsPrepend,
      List.foldl_cons,List.foldl_nil,Bool.false_eq_true,ite_false,ite_true] using run

private def cutRowsFinish (shared acc : List CutRowsSymbol) :
    CutRowsRun (cutRowsCfg (some (.move .clearShared)) (cutRowsReady [] shared acc))
      (haltList steinerUnaryCutRowsMachine acc.reverse) (shared.length+acc.length+2) := by
  have clear := cutRowsMove .clearShared shared.reverse {output := acc}
  have replay := cutRowsMove .finish acc {}
  simp only [cutRowsMoveFrom,cutRowsMoveTo,cutRowsMoveNext,cutRowsPut,cutRowsGet,cutRowsPrepend,List.foldl_cons,
    List.foldl_nil,List.append_nil,List.length_reverse] at clear replay
  rw [cutRowsHalt]
  apply cutRowsWithin (cutRowsThen clear replay)
  omega

private def cutRowsSaved (rest shared acc keys : List CutRowsSymbol) : CutRowsWords :=
  {cutRowsReady rest shared acc with row := keys}

private theorem cutRowsPassiveTape (rest shared acc keys : List CutRowsSymbol) (i : Fin 40) (below : i.val < 34) :
    cutRowsTapes (cutRowsSaved rest shared acc keys) i = [] := by
  have apart (j : Fin 40) (above : 34 ≤ j.val) : i ≠ j := by
    intro same; subst j; omega
  simp only [cutRowsTapes,cutRowsSaved,cutRowsReady,apart 34 (by decide),apart 35 (by decide),apart 36 (by decide),
    apart 37 (by decide),apart 38 (by decide),apart 39 (by decide),ite_false,ite_self]

private noncomputable def cutRowsMounted (rest shared acc keys : List CutRowsSymbol) (c : CutRowsChild.Cfg) :
    steinerUnaryCutRowsMachine.Cfg :=
  StackIndexEmbedding.configuration cutRowsChildSlots (cutRowsTapes (cutRowsSaved rest shared acc keys))
    (cutRowsChildTag.returningConfiguration .inspect c)

private noncomputable def cutRowsMountRun (rest shared acc keys : List CutRowsSymbol)
    {a b : CutRowsChild.Cfg} {time : ℕ} (run : EvalsToInTime CutRowsChild.step a (some b) time) :
    CutRowsRun (cutRowsMounted rest shared acc keys a) (cutRowsMounted rest shared acc keys b) time := by
  have move {c d : CutRowsChild.Cfg} (step : CutRowsChild.step c = some d) :
      steinerUnaryCutRowsMachine.step (cutRowsMounted rest shared acc keys c) = some (cutRowsMounted rest shared acc keys d) := by
    have ret := cutRowsChildTag.step_embedded_return .inspect (host := cutRowsChildCode) (fun _ => rfl) step
    have lift := StackIndexEmbedding.step_on cutRowsChildSlots (base := cutRowsChildCode)
      (cutRowsTapes (cutRowsSaved rest shared acc keys)) (cutRowsChildTag.returningConfiguration .inspect c)
    rw [ret] at lift
    rcases c with ⟨label,state,stk⟩
    cases label with
    | none => contradiction
    | some label => exact lift
  have trace := iterate_map_some (cutRowsMounted rest shared acc keys) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem cutRowsMountedTapes (port : Fin 34) (word rest shared acc keys : List CutRowsSymbol)
    (active : Fin 34 → List CutRowsSymbol) (shape : ∀ i, active i = if i = port then word else []) :
    let saved := cutRowsTapes (cutRowsSaved rest shared acc keys)
    StackIndexEmbedding.tapesAt cutRowsChildSlots active saved =
      Function.update saved (cutRowsChildSlots port) word := by
  dsimp only
  funext i
  by_cases used : ∃ j, cutRowsChildSlots j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = port
    · subst j; simp
    · rw [Function.update_of_ne (cutRowsChildSlots.injective.ne equal),ite_eq_right equal,cutRowsPassiveTape _ _ _ _ _ j.isLt]
  · have outside : ∀ j, cutRowsChildSlots j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem cutRowsBoundary (label : CutRowsLabel) (rest shared acc keys : List CutRowsSymbol)
    (words : CutRowsWords) (port : Fin 34) (word : List CutRowsSymbol) (c : CutRowsChild.Cfg)
    (labelEq : (cutRowsChildTag.returningConfiguration .inspect c).l = some label)
    (registerEq : c.var = CutRowsChild.initialState)
    (tapesEq : ∀ i, (c.stk i).map id = if i = port then word else [])
    (wordAt : Function.update (cutRowsTapes (cutRowsSaved rest shared acc keys))
      (cutRowsChildSlots port) word = cutRowsTapes words) :
    cutRowsMounted rest shared acc keys c = cutRowsCfg (some label) words := by
  change (⟨(cutRowsChildTag.returningConfiguration .inspect c).l,(none,c.var),
    StackIndexEmbedding.tapesAt cutRowsChildSlots (fun i => (c.stk i).map id)
      (cutRowsTapes (cutRowsSaved rest shared acc keys))⟩ : steinerUnaryCutRowsMachine.Cfg) = _
  rw [labelEq,registerEq,cutRowsMountedTapes port word rest shared acc keys _ tapesEq,wordAt]
  rfl

private noncomputable def cutRowsChildRun (rest shared acc keys : List CutRowsSymbol)
    {input output : List CutRowsSymbol} {time : ℕ} (run : TM2OutputsInTime CutRowsChild input (some output) time) :
    CutRowsRun (cutRowsCfg (some cutRowsChildStart) {cutRowsSaved rest shared acc keys with query := input})
      (cutRowsCfg (some .inspect) {cutRowsSaved rest shared acc keys with answer := output}) time := by
  let saved := cutRowsSaved rest shared acc keys
  have beginChild := cutRowsBoundary cutRowsChildStart rest shared acc keys {saved with query := input} 5 input
    (initList CutRowsChild input) rfl rfl (by
      intro i
      rw [List.map_id]
      rfl) (cutRowsWrite saved .query input)
  have done := cutRowsBoundary .inspect rest shared acc keys {saved with answer := output} 0 output
    (haltList CutRowsChild output) rfl rfl (by
      intro i
      rw [List.map_id]
      rfl) (cutRowsWrite saved .answer output)
  have lifted := cutRowsMountRun rest shared acc keys run
  rw [beginChild,done] at lifted
  exact lifted

private theorem cutRowsEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private theorem cutRowsStreamNil {n : ℕ} : encodeSteinerUnaryCutRowStream ([] : List (Fin n × Fin n)) = [] := rfl

private theorem cutRowsStreamCount {n : ℕ} (arcs : List (Fin n × Fin n)) :
    arcs.length ≤ (encodeSteinerUnaryCutRowStream arcs).length := by
  induction arcs with
  | nil => exact le_rfl
  | cons edge arcs ih =>
    simp only [cutRowsStreamCons,List.length_append,cutRowsKeyLength,List.length_cons]
    omega

private noncomputable def cutRowsStepTime (size : ℕ) : ℕ := steinerUnaryCutArcMachine_polytime.time.eval size+5*size+5

private noncomputable def cutRowsLoop {n : ℕ} (arcs residual : List (Fin n × Fin n)) (source : Fin n)
    (maximum : ℕ) (acc : List CutRowsSymbol)
    (inputFits : (cutRowsShared residual source).length+(encodeSteinerUnaryCutRowStream arcs).length ≤ maximum)
    (outputFits : acc.length+(encodeSteinerUnaryCutRowStream arcs).length ≤ maximum) :
    CutRowsRun (cutRowsCfg (some (.key false)) (cutRowsReady (encodeSteinerUnaryCutRowStream arcs) (cutRowsShared residual source) acc))
      (haltList steinerUnaryCutRowsMachine (acc.reverse++steinerUnaryCutRowsAnswer arcs residual source))
      (arcs.length*cutRowsStepTime maximum+(2*maximum+3)) := by
  let S := cutRowsShared residual source
  induction arcs generalizing acc with
  | nil =>
    have stop := cutRowsOne (cutRowsReadDone (cutRowsReady [] S acc))
    have all := cutRowsThen stop (cutRowsFinish S acc)
    simp only [cutRowsStreamNil,steinerUnaryCutRowsAnswer,steinerResidualCutArcRows,List.filter_nil,List.append_nil]
    apply cutRowsWithin all
    change S.length+0 ≤ maximum at inputFits
    change acc.length+0 ≤ maximum at outputFits
    change 1+(S.length+acc.length+2) ≤ 0*cutRowsStepTime maximum+(2*maximum+3)
    omega
  | cons edge arcs ih =>
    let R := encodeSteinerUnaryCutRowStream arcs
    let T := cutRowsKey edge.1.val
    let H := cutRowsKey edge.2.val
    let K := T++H
    let U := encodeSteinerUnaryCutArc residual source edge
    let p := steinerUnaryCutArcMachine_polytime.time
    let keep := steinerCutArcDecision residual source edge
    let newAcc := if keep then K.reverse++acc else acc
    have streamShape : encodeSteinerUnaryCutRowStream (edge::arcs) = T++(H++R) := cutRowsStreamCons edge arcs
    have streamLength : (encodeSteinerUnaryCutRowStream (edge::arcs)).length = K.length+R.length := by
      rw [streamShape,← List.append_assoc,List.length_append]
    have queryShape : U = K++S := (cutRowsQuery residual source edge).trans (List.append_assoc _ _ _).symm
    rw [streamLength] at inputFits outputFits
    change S.length+(K.length+R.length) ≤ maximum at inputFits
    have sfit : S.length ≤ maximum := by omega
    have kfit : K.length ≤ maximum := by omega
    have queryFits : U.length ≤ maximum := by rw [queryShape,List.length_append]; omega
    have timeFits := cutRowsEvalMono p queryFits
    change p.eval U.length ≤ p.eval maximum at timeFits
    have read : CutRowsRun (cutRowsCfg (some (.key false)) (cutRowsReady (encodeSteinerUnaryCutRowStream (edge::arcs)) S acc))
        (cutRowsCfg (some (.move .copyShared)) {cutRowsReady R S acc with keys := K.reverse}) K.length := by
      rw [streamShape,show K.length = T.length+H.length from List.length_append]
      exact cutRowsRowKeys edge.1.val edge.2.val R S acc
    have pack := cutRowsPack K R S acc
    rw [← queryShape] at pack
    have child := steinerUnaryCutArcMachine_polytime.outputsFun ⟨n,residual,source,edge⟩
    change TM2OutputsInTime CutRowsChild (U.map id) (some ([steinerGraphSeedWordSymbol (some keep)].map id)) (p.eval U.length) at child
    simp only [List.map_id] at child
    have run := cutRowsChildRun R S acc K child
    have inspect := cutRowsOne (cutRowsInspect keep (cutRowsSaved R S acc K))
    have save := cutRowsSave keep K R S acc
    have step := cutRowsThen (cutRowsThen (cutRowsThen (cutRowsThen read pack) run) inspect) save
    have restInput : S.length+R.length ≤ maximum := by omega
    have restOutput : newAcc.length+R.length ≤ maximum := by
      cases flag : keep <;> simp only [newAcc,flag,Bool.false_eq_true,ite_false,ite_true,List.length_append,List.length_reverse] <;> omega
    have tail := ih newAcc restInput restOutput
    have all := cutRowsThen step tail
    have outShape : newAcc.reverse++steinerUnaryCutRowsAnswer arcs residual source =
        acc.reverse++steinerUnaryCutRowsAnswer (edge::arcs) residual source := by
      change newAcc.reverse++encodeSteinerUnaryCutRowStream (arcs.filter (steinerCutArcDecision residual source)) =
        acc.reverse++encodeSteinerUnaryCutRowStream ((edge::arcs).filter (steinerCutArcDecision residual source))
      rw [List.filter_cons,← show keep = steinerCutArcDecision residual source edge from rfl]
      cases flag : keep <;>
        simp only [newAcc,flag,Bool.false_eq_true,ite_false,ite_true,List.reverse_append,List.reverse_reverse,
          cutRowsStreamCons,K,T,H,List.append_assoc]
    rw [outShape] at all
    apply cutRowsWithin all
    change K.length+(2*S.length+K.length+3)+p.eval U.length+1+(K.length+1)+
      (arcs.length*cutRowsStepTime maximum+(2*maximum+3)) ≤
      (arcs.length+1)*cutRowsStepTime maximum+(2*maximum+3)
    rw [Nat.succ_mul arcs.length (cutRowsStepTime maximum)]
    change _ ≤ arcs.length*cutRowsStepTime maximum+(p.eval maximum+5*maximum+5)+(2*maximum+3)
    omega

/-- Charge one query for each original row, plus preparation and final output. -/
noncomputable def steinerUnaryCutRowsTime (size : ℕ) : ℕ := size*cutRowsStepTime size+3*size+4

/-- The native cut scan returns the complete ordered cut, including repeated retained rows. -/
noncomputable def steinerUnaryCutRowsMachine_run {n : ℕ} (arcs residual : List (Fin n × Fin n)) (source : Fin n) :
    let input := encodeSteinerUnaryCutRows arcs residual source
    TM2OutputsInTime steinerUnaryCutRowsMachine input (some (steinerUnaryCutRowsAnswer arcs residual source))
      (steinerUnaryCutRowsTime input.length) := by
  let I := encodeSteinerUnaryCutRows arcs residual source
  let X := I.length
  let S := cutRowsShared residual source
  let R := encodeSteinerUnaryCutRowStream arcs
  have length : X = S.length+1+R.length := by
    change (S++cutRowsDelimiter::R).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have start : CutRowsRun (initList steinerUnaryCutRowsMachine I)
      (cutRowsCfg (some (.key false)) (cutRowsReady R S [])) (S.length+1) := by
    rw [cutRowsInit]
    change CutRowsRun (cutRowsCfg (some .archive) {input := S++cutRowsDelimiter::R})
      (cutRowsCfg (some (.key false)) (cutRowsReady R S [])) _
    simpa only [List.append_nil,cutRowsReady] using cutRowsArchive S R (cutRowsSharedSafe residual source) {}
  have inputFits : S.length+R.length ≤ X := by omega
  have outputFits : ([] : List CutRowsSymbol).length+R.length ≤ X := by simp only [List.length_nil,Nat.zero_add]; omega
  have filter := cutRowsLoop arcs residual source X [] inputFits outputFits
  simp only [List.reverse_nil,List.nil_append] at filter
  have all := cutRowsThen start filter
  change TM2OutputsInTime steinerUnaryCutRowsMachine I (some (steinerUnaryCutRowsAnswer arcs residual source)) (steinerUnaryCutRowsTime X)
  apply cutRowsWithin all
  have rowFrameFits : R.length ≤ X := by omega
  have rowCount : arcs.length ≤ X := (cutRowsStreamCount arcs).trans rowFrameFits
  have clock := Nat.mul_le_mul_right (cutRowsStepTime X) rowCount
  change S.length+1+(arcs.length*cutRowsStepTime X+(2*X+3)) ≤ X*cutRowsStepTime X+3*X+4
  omega

/-- A uniform transition polynomial for the original arc stream and its residual graph. -/
noncomputable def steinerUnaryCutRowsMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × Fin n =>
        encodeSteinerUnaryCutRows input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryCutRowsAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryCutRowsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*(steinerUnaryCutArcMachine_polytime.time+Polynomial.C 5*Polynomial.X+Polynomial.C 5)+
    Polynomial.C 3*Polynomial.X+Polynomial.C 4
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,steinerUnaryCutRowsTime,cutRowsStepTime] using
      steinerUnaryCutRowsMachine_run input.2.1 input.2.2.1 input.2.2.2

/-- Filtering original row occurrences never enlarges their encoded stream. -/
theorem steinerUnaryCutRowsAnswer_length_le {n : ℕ} (arcs residual : List (Fin n × Fin n)) (source : Fin n) :
    (steinerUnaryCutRowsAnswer arcs residual source).length ≤ (encodeSteinerUnaryCutRowStream arcs).length := by
  unfold steinerUnaryCutRowsAnswer steinerResidualCutArcRows
  induction arcs with
  | nil => exact le_rfl
  | cons edge arcs ih =>
    rw [List.filter_cons]
    cases steinerCutArcDecision residual source edge <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,cutRowsStreamCons,List.length_append] <;> omega

/-- The native residual scan produces exactly the graph portion of the cut input. -/
theorem encodeSteinerUnaryCutRows_flowInput {n : ℕ} (arcs : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source : Fin n) :
    encodeSteinerUnaryCutRows arcs (steinerResidualArcRows rows) source =
      (encodeSteinerUnaryRoundPriorVector [source.val]).map (Sum.inr ∘ Sum.inr)++
        (steinerUnaryResidualGraphAnswer rows++Sum.inl ()::encodeSteinerUnaryCutRowStream arcs) := by
  simp only [encodeSteinerUnaryCutRows,cutRowsShared,cutRowsKey,cutRowsTally,cutRowsEnd,cutRowsGraph,cutRowsDelimiter,
    steinerUnaryResidualGraphAnswer,encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_append,List.map_replicate,List.map_singleton,List.append_assoc]
  rfl

end OnlineReachabilityPreservers
