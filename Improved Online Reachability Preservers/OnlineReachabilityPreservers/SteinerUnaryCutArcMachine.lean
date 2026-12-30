import OnlineReachabilityPreservers.SteinerUnaryGraphShortestPathMachine

/-! Decide whether one arc leaves a source's reachable side in a supplied graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CutArcSymbol := SteinerGraphSeedStartSymbol
private abbrev CutArcChild := steinerUnaryGraphShortestPathMachine
private instance : Fintype CutArcChild.Λ := CutArcChild.ΛFin
private instance : Fintype CutArcChild.σ := CutArcChild.σFin

private def cutArcTally : CutArcSymbol := steinerGraphSeedWordSymbol (some true)
private def cutArcEnd : CutArcSymbol := steinerGraphSeedWordSymbol none
private def cutArcFlag (keep : Bool) : CutArcSymbol := steinerGraphSeedWordSymbol (some keep)
private def cutArcKey (value : ℕ) : List CutArcSymbol := List.replicate value cutArcTally++[cutArcEnd]
private def cutArcGraph {n : ℕ} (rows : List (Fin n × Fin n)) : List CutArcSymbol :=
  (encodeSteinerUnaryGraphHopCodes rows).map (Sum.inr ∘ Sum.inr)

private theorem cutArcQuery {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    encodeSteinerUnaryGraphShortestPath rows source target = cutArcKey target.val++(cutArcKey source.val++cutArcGraph rows) := by
  simp only [encodeSteinerUnaryGraphShortestPath,encodeSteinerUnaryGraphHopLookup,cutArcKey,cutArcGraph,cutArcTally,cutArcEnd,
    encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.map_replicate,
    List.map_singleton,List.append_assoc]
  rfl

/-- Precede the raw graph with the candidate's tail and head and the residual search source. -/
def encodeSteinerUnaryCutArc {n : ℕ} (rows : List (Fin n × Fin n)) (source : Fin n) (edge : Fin n × Fin n) : List CutArcSymbol :=
  cutArcKey edge.1.val++(cutArcKey edge.2.val++(cutArcKey source.val++cutArcGraph rows))

/-- The native route answers distinguish reached and unreached vertices by the leading marker. -/
def steinerCutArcDecision {n : ℕ} (rows : List (Fin n × Fin n)) (source : Fin n) (edge : Fin n × Fin n) : Bool :=
  !(steinerUnaryGraphShortestPathAnswer rows source edge.1).isEmpty &&
    (steinerUnaryGraphShortestPathAnswer rows source edge.2).isEmpty

private theorem cutArcReached {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    (steinerUnaryGraphShortestPathAnswer rows source target).isEmpty = false ↔ Reach rows.toFinset source target := by
  rcases steinerUnaryGraphShortestPathAnswer_spec rows source target with ⟨empty,unreachable⟩ | ⟨path,shape,walk,_,_⟩
  · rw [empty]
    simp [unreachable]
  · rw [shape]
    have reachable : Reach rows.toFinset source target := walk.1.reachable
    simp [encodeSteinerUnaryScoredPathAnswer,reachable]

/-- Keep the candidate exactly when its tail is reachable and its head is unreached. -/
theorem steinerCutArcDecision_spec {n : ℕ} (rows : List (Fin n × Fin n)) (source : Fin n) (edge : Fin n × Fin n) :
    steinerCutArcDecision rows source edge = true ↔
      Reach rows.toFinset source edge.1 ∧ ¬ Reach rows.toFinset source edge.2 := by
  have fromTail : (!(steinerUnaryGraphShortestPathAnswer rows source edge.1).isEmpty) = true ↔
      Reach rows.toFinset source edge.1 := by
    rw [← cutArcReached rows source edge.1]
    cases (steinerUnaryGraphShortestPathAnswer rows source edge.1).isEmpty <;> decide
  rw [steinerCutArcDecision,Bool.and_eq_true,fromTail,← cutArcReached rows source edge.2]
  cases (steinerUnaryGraphShortestPathAnswer rows source edge.2).isEmpty <;> simp

def steinerUnaryCutArcAnswer {n : ℕ} (rows : List (Fin n × Fin n)) (source : Fin n) (edge : Fin n × Fin n) : List CutArcSymbol :=
  [cutArcFlag (steinerCutArcDecision rows source edge)]

private inductive CutArcPhase where
  | first | second (tailReached : Bool)
  deriving Fintype

private inductive CutArcMove where
  | archive | feedFirst | drainFirst (reached : Bool) | feedSecond (reached : Bool) | finish (keep : Bool)
  deriving DecidableEq, Fintype

private inductive CutArcLabel where
  | key (head : Bool) | move (part : CutArcMove) | inspect (phase : CutArcPhase)
  | probe (phase : CutArcPhase) (label : CutArcChild.Λ)
  deriving Fintype

private inductive CutArcPort where
  | input | answer | first | second
  deriving DecidableEq

private def cutArcSlot : CutArcPort → Fin 34
  | .input => 5
  | .answer => 0
  | .first => 32
  | .second => 33

private abbrev CutArcRegister := Option CutArcSymbol × CutArcChild.σ
private abbrev CutArcCode := StackMachineTag.Program (Fin 34) CutArcSymbol CutArcLabel CutArcRegister

private def cutArcInitial : CutArcRegister := (none,CutArcChild.initialState)
private def cutArcNext (label : CutArcLabel) : CutArcCode := load (fun _ => cutArcInitial) (goto fun _ => label)
private def cutArcStop : CutArcCode := load (fun _ => cutArcInitial) halt
private def cutArcPop (port : CutArcPort) (rest : CutArcCode) : CutArcCode :=
  pop (cutArcSlot port) (fun _ word => (word,CutArcChild.initialState)) rest

private def cutArcKeep (ports : List CutArcPort) (rest : CutArcCode) : CutArcCode :=
  ports.foldr (fun port code => push (cutArcSlot port) (fun r => r.1.getD cutArcEnd) code) rest

private def cutArcChildStart (phase : CutArcPhase) : CutArcLabel := .probe phase CutArcChild.main

private def cutArcMoveFrom : CutArcMove → CutArcPort
  | .archive => .input
  | .feedFirst => .first
  | .feedSecond _ => .second
  | .drainFirst _ | .finish _ => .answer

private def cutArcMoveTo : CutArcMove → List CutArcPort
  | .archive => [.first,.second]
  | .feedFirst | .feedSecond _ => [.input]
  | .drainFirst _ | .finish _ => []

private def cutArcMoveNext : CutArcMove → Option CutArcLabel
  | .archive => some (.move .feedFirst)
  | .feedFirst => some (cutArcChildStart .first)
  | .drainFirst reached => some (.move (.feedSecond reached))
  | .feedSecond reached => some (cutArcChildStart (.second reached))
  | .finish _ => none

private def cutArcMovePrefix : CutArcMove → Option (CutArcPort × CutArcSymbol)
  | .finish keep => some (.answer,cutArcFlag keep)
  | _ => none

private def cutArcMoveEnd (part : CutArcMove) : CutArcCode :=
  let next := (cutArcMoveNext part).elim cutArcStop cutArcNext
  (cutArcMovePrefix part).elim next (fun (port,symbol) => push (cutArcSlot port) (fun _ => symbol) next)

private def cutArcChildTag (phase : CutArcPhase) :
    StackMachineTag CutArcSymbol CutArcSymbol CutArcChild.Λ CutArcLabel
      CutArcChild.σ CutArcRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister r := r.2
  writeLabel := .probe phase
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def cutArcChildSlots : Fin 32 ↪ Fin 34 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 34 → ℕ) same)

private def cutArcChildCode : CutArcLabel →
    StackMachineTag.Program (Fin 32) CutArcSymbol CutArcLabel CutArcRegister
  | .probe phase label => (cutArcChildTag phase).returningStatement (.inspect phase) (CutArcChild.m label)
  | _ => halt

private def cutArcKeyPort (head : Bool) : CutArcPort := if head then .second else .first
private def cutArcAfterKey (head : Bool) : CutArcLabel := if head then .move .archive else .key true

private def cutArcAfterAnswer (phase : CutArcPhase) (reached : Bool) : CutArcMove :=
  match phase with
  | .first => .drainFirst reached
  | .second tailReached => .finish (tailReached && !reached)

private def cutArcProgram : CutArcLabel → CutArcCode
  | .key head => cutArcPop .input <| cutArcKeep [cutArcKeyPort head] <|
      branch (fun r => decide (r.1 = some cutArcEnd))
        (cutArcNext (cutArcAfterKey head)) (cutArcNext (.key head))
  | .move part => cutArcPop (cutArcMoveFrom part) <|
      branch (fun r => r.1.isSome) (cutArcKeep (cutArcMoveTo part) (cutArcNext (.move part))) (cutArcMoveEnd part)
  | .inspect phase => cutArcPop .answer <|
      branch (fun r => r.1.isSome) (cutArcNext (.move (cutArcAfterAnswer phase true)))
        (cutArcNext (.move (cutArcAfterAnswer phase false)))
  | .probe phase label => StackIndexEmbedding.statement cutArcChildSlots (cutArcChildCode (.probe phase label))

/-- Run both graph queries on the same raw graph and retain their cut decision. -/
abbrev steinerUnaryCutArcMachine : FinTM2 where
  K := Fin 34
  k₀ := 5
  k₁ := 0
  Γ _ := CutArcSymbol
  Λ := CutArcLabel
  main := .key false
  σ := CutArcRegister
  initialState := cutArcInitial
  m := cutArcProgram

@[ext]
private structure CutArcWords where
  input : List CutArcSymbol := []
  answer : List CutArcSymbol := []
  first : List CutArcSymbol := []
  second : List CutArcSymbol := []

private def cutArcGet (words : CutArcWords) : CutArcPort → List CutArcSymbol
  | .input => words.input
  | .answer => words.answer
  | .first => words.first
  | .second => words.second

private def cutArcPut (words : CutArcWords) (port : CutArcPort) (word : List CutArcSymbol) : CutArcWords :=
  match port with
  | .input => {words with input := word}
  | .answer => {words with answer := word}
  | .first => {words with first := word}
  | .second => {words with second := word}

private def cutArcTapes (words : CutArcWords) (i : Fin 34) : List CutArcSymbol :=
  if i = 5 then words.input else if i = 0 then words.answer else if i = 32 then words.first
  else if i = 33 then words.second else []

private def cutArcCfg (label : Option CutArcLabel) (words : CutArcWords) : steinerUnaryCutArcMachine.Cfg :=
  ⟨label,cutArcInitial,cutArcTapes words⟩

private abbrev CutArcRun (a b : steinerUnaryCutArcMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryCutArcMachine.step a (some b) time

private def cutArcOne {a b : steinerUnaryCutArcMachine.Cfg}
    (step : steinerUnaryCutArcMachine.step a = some b) : CutArcRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def cutArcThen {a b c : steinerUnaryCutArcMachine.Cfg} {x y : ℕ}
    (first : CutArcRun a b x) (second : CutArcRun b c y) : CutArcRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def cutArcWithin {a b : steinerUnaryCutArcMachine.Cfg} {x y : ℕ}
    (run : CutArcRun a b x) (fits : x ≤ y) : CutArcRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem cutArcRead (words : CutArcWords) (port : CutArcPort) :
    cutArcTapes words (cutArcSlot port) = cutArcGet words port := by
  cases port <;> rfl

private theorem cutArcWrite (words : CutArcWords) (port : CutArcPort) (data : List CutArcSymbol) :
    Function.update (cutArcTapes words) (cutArcSlot port) data =
      cutArcTapes (cutArcPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem cutArcGetPut (words : CutArcWords) (port read : CutArcPort) (data : List CutArcSymbol) :
    cutArcGet (cutArcPut words port data) read = if read = port then data else cutArcGet words read := by
  cases port <;> cases read <;> rfl

private theorem cutArcPutPut (words : CutArcWords) (port : CutArcPort)
    (first second : List CutArcSymbol) :
    cutArcPut (cutArcPut words port first) port second = cutArcPut words port second := by
  cases port <;> rfl

private theorem cutArcWordsEq {a b : CutArcWords} (equal : ∀ port, cutArcGet a port = cutArcGet b port) :
    a = b :=
  CutArcWords.ext (equal .input) (equal .answer) (equal .first) (equal .second)

private def cutArcPrepend (ports : List CutArcPort) (data : List CutArcSymbol)
    (words : CutArcWords) : CutArcWords :=
  ports.foldl (fun ws port => cutArcPut ws port (data++cutArcGet ws port)) words

private theorem cutArcPrependRead (ports : List CutArcPort) (unique : ports.Nodup)
    (data : List CutArcSymbol) (words : CutArcWords) (port : CutArcPort) :
    cutArcGet (cutArcPrepend ports data words) port =
      if port ∈ ports then data++cutArcGet words port else cutArcGet words port := by
  induction ports generalizing words with
  | nil => simp [cutArcPrepend]
  | cons headPort rest ih =>
    let next := cutArcPut words headPort (data++cutArcGet words headPort)
    have separate := List.nodup_cons.mp unique
    change cutArcGet (cutArcPrepend rest data next) port =
      if port ∈ headPort::rest then data++cutArcGet words port else cutArcGet words port
    rw [ih separate.2,cutArcGetPut]
    by_cases same : port = headPort
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem cutArcPrependEmpty (ports : List CutArcPort) (unique : ports.Nodup) (words : CutArcWords) :
    cutArcPrepend ports [] words = words := by
  apply cutArcWordsEq
  intro port
  simp only [cutArcPrependRead ports unique,List.nil_append,ite_self]

private theorem cutArcPrependAppend (ports : List CutArcPort) (unique : ports.Nodup)
    (first second : List CutArcSymbol) (words : CutArcWords) :
    cutArcPrepend ports first (cutArcPrepend ports second words) = cutArcPrepend ports (first++second) words := by
  apply cutArcWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [cutArcPrependRead ports unique,present,List.append_assoc]

private theorem cutArcPrependWrite (ports : List CutArcPort) (unique : ports.Nodup)
    (part : CutArcPort) (apart : part ∉ ports) (prefixWord data : List CutArcSymbol) (words : CutArcWords) :
    cutArcPrepend ports prefixWord (cutArcPut words part data) =
      cutArcPut (cutArcPrepend ports prefixWord words) part data := by
  apply cutArcWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [cutArcPrependRead ports unique,cutArcGetPut,apart]
  · simp [cutArcPrependRead ports unique,cutArcGetPut,same]

private theorem cutArcKeepStepAux (ports : List CutArcPort) (symbol : CutArcSymbol)
    (rest : CutArcCode) (words : CutArcWords) :
    TM2.stepAux (cutArcKeep ports rest)
        (some symbol,CutArcChild.initialState)
        (cutArcTapes words) =
      TM2.stepAux rest
        (some symbol,CutArcChild.initialState)
        (cutArcTapes (cutArcPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (cutArcKeep ports rest) _ (Function.update (cutArcTapes words) (cutArcSlot port)
        (symbol::cutArcTapes words (cutArcSlot port))) = _
    rw [cutArcRead,cutArcWrite]
    exact ih _

private theorem cutArcMoveUnique (part : CutArcMove) : (cutArcMoveTo part).Nodup := by
  cases part <;> decide +revert

private theorem cutArcMoveApart (part : CutArcMove) : cutArcMoveFrom part ∉ cutArcMoveTo part := by
  cases part <;> decide +revert

private def cutArcFinalWords (part : CutArcMove) (words : CutArcWords) : CutArcWords :=
  (cutArcMovePrefix part).elim words fun (port,symbol) => cutArcPut words port (symbol::cutArcGet words port)

private theorem cutArcMoveOne (part : CutArcMove) (symbol : CutArcSymbol) (tail : List CutArcSymbol)
    (words : CutArcWords) :
    steinerUnaryCutArcMachine.step
      (cutArcCfg (some (.move part)) (cutArcPut words (cutArcMoveFrom part) (symbol::tail))) =
      some (cutArcCfg (some (.move part))
        (cutArcPut (cutArcPrepend (cutArcMoveTo part) [symbol] words) (cutArcMoveFrom part) tail)) := by
  change some (TM2.stepAux (cutArcProgram (.move part)) cutArcInitial
    (cutArcTapes (cutArcPut words (cutArcMoveFrom part) (symbol::tail)))) = _
  simp only [cutArcProgram,cutArcPop,TM2.stepAux,cutArcRead,cutArcGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,cutArcWrite,cutArcPutPut]
  rw [cutArcKeepStepAux,cutArcPrependWrite _ (cutArcMoveUnique part) _ (cutArcMoveApart part)]
  rfl

private theorem cutArcMoveLast (part : CutArcMove) (words : CutArcWords) :
    steinerUnaryCutArcMachine.step
      (cutArcCfg (some (.move part)) (cutArcPut words (cutArcMoveFrom part) [])) =
      some (cutArcCfg (cutArcMoveNext part) (cutArcFinalWords part (cutArcPut words (cutArcMoveFrom part) []))) := by
  change some (TM2.stepAux (cutArcProgram (.move part)) cutArcInitial
    (cutArcTapes (cutArcPut words (cutArcMoveFrom part) []))) = _
  simp only [cutArcProgram,cutArcPop,TM2.stepAux,cutArcRead,cutArcGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,cutArcWrite,cutArcPutPut]
  unfold cutArcMoveEnd cutArcFinalWords
  cases chosen : cutArcMovePrefix part with
  | none => cases cutArcMoveNext part <;> rfl
  | some pair =>
    obtain ⟨port,symbol⟩ := pair
    change some (TM2.stepAux ((cutArcMoveNext part).elim cutArcStop cutArcNext) cutArcInitial
      (Function.update _ _ _)) = _
    rw [cutArcWrite]
    simp only [cutArcRead]
    cases cutArcMoveNext part <;> rfl

private def cutArcMove (part : CutArcMove) (word : List CutArcSymbol) (words : CutArcWords) :
    CutArcRun (cutArcCfg (some (.move part)) (cutArcPut words (cutArcMoveFrom part) word))
      (cutArcCfg (cutArcMoveNext part) (cutArcFinalWords part (cutArcPut
        (cutArcPrepend (cutArcMoveTo part) word.reverse words) (cutArcMoveFrom part) []))) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,cutArcPrependEmpty _ (cutArcMoveUnique part)]
    exact cutArcOne (cutArcMoveLast part words)
  | cons symbol word ih =>
    have first := cutArcOne (cutArcMoveOne part symbol word words)
    have all := cutArcThen first (ih (cutArcPrepend (cutArcMoveTo part) [symbol] words))
    rw [cutArcPrependAppend _ (cutArcMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem cutArcKeySucc (value : ℕ) : cutArcKey (value+1) = cutArcTally::cutArcKey value := by
  simp only [cutArcKey,List.replicate_succ,List.cons_append]

private theorem cutArcKeyLength (value : ℕ) : (cutArcKey value).length = value+1 := by
  simp only [cutArcKey,List.length_append,List.length_replicate,List.length_singleton]

private theorem cutArcInit (word : List CutArcSymbol) :
    initList steinerUnaryCutArcMachine word = cutArcCfg (some (.key false)) {input := word} := by
  apply congrArg (fun stk : Fin 34 → List CutArcSymbol =>
    (⟨some (.key false),cutArcInitial,stk⟩ : steinerUnaryCutArcMachine.Cfg))
  funext i
  simp [steinerUnaryCutArcMachine,cutArcTapes]

private theorem cutArcHalt (word : List CutArcSymbol) :
    haltList steinerUnaryCutArcMachine word = cutArcCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 34 → List CutArcSymbol =>
    (⟨none,cutArcInitial,stk⟩ : steinerUnaryCutArcMachine.Cfg))
  funext i
  by_cases out : i = 0
  · subst i; rfl
  · simp [steinerUnaryCutArcMachine,cutArcTapes,out]

private theorem cutArcKeyStep (head last : Bool) (word : List CutArcSymbol) (words : CutArcWords) :
    let symbol := if last then cutArcEnd else cutArcTally
    steinerUnaryCutArcMachine.step (cutArcCfg (some (.key head)) {words with input := symbol::word}) =
      some (cutArcCfg (some (if last then cutArcAfterKey head else .key head))
        (cutArcPut {words with input := word} (cutArcKeyPort head) (symbol::cutArcGet words (cutArcKeyPort head)))) := by
  cases head <;> cases last <;>
    change some (⟨some _,cutArcInitial,Function.update (Function.update (cutArcTapes {words with input := _::_})
      (cutArcSlot .input) word) (cutArcSlot _) _⟩ : steinerUnaryCutArcMachine.Cfg) = _ <;>
    rw [cutArcWrite,cutArcWrite] <;> rfl

private def cutArcReadKey (head : Bool) (value : ℕ) (word : List CutArcSymbol) (words : CutArcWords) :
    CutArcRun (cutArcCfg (some (.key head)) {words with input := cutArcKey value++word})
      (cutArcCfg (some (cutArcAfterKey head)) (cutArcPut {words with input := word} (cutArcKeyPort head)
        ((cutArcKey value).reverse++cutArcGet words (cutArcKeyPort head)))) (value+1) := by
  induction value generalizing words with
  | zero => exact cutArcOne (cutArcKeyStep head true word words)
  | succ value ih =>
    have scan := cutArcOne (cutArcKeyStep head false (cutArcKey value++word) words)
    have rest := ih (cutArcPut words (cutArcKeyPort head) (cutArcTally::cutArcGet words (cutArcKeyPort head)))
    cases head <;> simpa only [cutArcKeyPort,cutArcPut,cutArcGet,cutArcKeySucc,Bool.false_eq_true,ite_false,ite_true,
      List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,Nat.add_comm] using
      cutArcThen scan rest

private theorem cutArcInspect (phase : CutArcPhase) (word : List CutArcSymbol) (words : CutArcWords) :
    steinerUnaryCutArcMachine.step (cutArcCfg (some (.inspect phase)) {words with answer := word}) =
      some (cutArcCfg (some (.move (cutArcAfterAnswer phase (!word.isEmpty)))) {words with answer := word.tail}) := by
  cases word <;>
    change some (⟨some (.move _),cutArcInitial,Function.update (cutArcTapes {words with answer := _})
      (cutArcSlot .answer) _⟩ : steinerUnaryCutArcMachine.Cfg) = _ <;>
    rw [cutArcWrite] <;> rfl

private def cutArcPrepare (tail head : ℕ) (shared : List CutArcSymbol) :
    let T := cutArcKey tail
    let H := cutArcKey head
    let input := T++(H++shared)
    CutArcRun (initList steinerUnaryCutArcMachine input)
      (cutArcCfg (some (cutArcChildStart .first)) {input := T++shared,second := (H++shared).reverse}) (2*input.length+2) := by
  let T := cutArcKey tail
  let H := cutArcKey head
  let X := (T++(H++shared)).length
  have readTail := cutArcReadKey false tail (H++shared) {}
  have readHead := cutArcReadKey true head shared {first := T.reverse}
  have archive := cutArcMove .archive shared {first := T.reverse,second := H.reverse}
  have feed := cutArcMove .feedFirst (shared.reverse++T.reverse) {second := (H++shared).reverse}
  simp only [cutArcKeyPort,cutArcAfterKey,Bool.false_eq_true,ite_false,ite_true,cutArcPut,cutArcGet,
    List.append_nil] at readTail readHead
  simp only [cutArcMoveFrom,cutArcMoveTo,cutArcMoveNext,cutArcFinalWords,cutArcMovePrefix,Option.elim_none,
    cutArcPut,cutArcGet,cutArcPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_append,
    List.reverse_reverse] at archive feed
  have all := cutArcThen (cutArcThen (cutArcThen readTail readHead) archive) feed
  change CutArcRun (initList steinerUnaryCutArcMachine (T++(H++shared)))
    (cutArcCfg (some (cutArcChildStart .first)) {input := T++shared,second := (H++shared).reverse}) (2*X+2)
  rw [cutArcInit,List.reverse_append]
  apply cutArcWithin all
  simp only [X,T,H,List.length_append,List.length_reverse,cutArcKeyLength]
  omega

private def cutArcNextQuery (reached : Bool) (payload query : List CutArcSymbol) :
    CutArcRun (cutArcCfg (some (.move (.drainFirst reached))) {answer := payload,second := query.reverse})
      (cutArcCfg (some (cutArcChildStart (.second reached))) {input := query}) (payload.length+query.length+2) := by
  have clear := cutArcMove (.drainFirst reached) payload {second := query.reverse}
  have next := cutArcMove (.feedSecond reached) query.reverse {}
  simp only [cutArcMoveFrom,cutArcMoveTo,cutArcMoveNext,cutArcFinalWords,cutArcMovePrefix,Option.elim_none,
    cutArcPut,cutArcGet,cutArcPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at clear next
  apply cutArcWithin (cutArcThen clear next)
  omega

private def cutArcFinish (keep : Bool) (payload : List CutArcSymbol) :
    CutArcRun (cutArcCfg (some (.move (.finish keep))) {answer := payload})
      (haltList steinerUnaryCutArcMachine [cutArcFlag keep]) (payload.length+1) := by
  rw [cutArcHalt]
  simpa only [cutArcMoveFrom,cutArcMoveTo,cutArcMoveNext,cutArcFinalWords,cutArcMovePrefix,Option.elim_some,
    cutArcPut,cutArcGet,cutArcPrepend,List.foldl_nil] using cutArcMove (.finish keep) payload {}

private theorem cutArcPassiveTape (second : List CutArcSymbol) (i : Fin 34) (below : i.val < 32) :
    cutArcTapes {second := second} i = [] := by
  have apart (j : Fin 34) (above : 32 ≤ j.val) : i ≠ j := by
    intro same; subst j; omega
  simp only [cutArcTapes,apart 32 (by decide),apart 33 (by decide),ite_false,ite_self]

private noncomputable def cutArcMounted (phase : CutArcPhase) (second : List CutArcSymbol) (c : CutArcChild.Cfg) :
    steinerUnaryCutArcMachine.Cfg :=
  StackIndexEmbedding.configuration cutArcChildSlots (cutArcTapes {second := second})
    ((cutArcChildTag phase).returningConfiguration (.inspect phase) c)

private noncomputable def cutArcMountRun (phase : CutArcPhase) (second : List CutArcSymbol)
    {a b : CutArcChild.Cfg} {time : ℕ} (run : EvalsToInTime CutArcChild.step a (some b) time) :
    CutArcRun (cutArcMounted phase second a) (cutArcMounted phase second b) time := by
  let tag := cutArcChildTag phase
  have move {c d : CutArcChild.Cfg} (step : CutArcChild.step c = some d) :
      steinerUnaryCutArcMachine.step (cutArcMounted phase second c) = some (cutArcMounted phase second d) := by
    have ret := tag.step_embedded_return (.inspect phase) (host := cutArcChildCode) (fun _ => rfl) step
    have lift := StackIndexEmbedding.step_on cutArcChildSlots (base := cutArcChildCode)
      (cutArcTapes {second := second}) (tag.returningConfiguration (.inspect phase) c)
    rw [ret] at lift
    rcases c with ⟨label,state,stk⟩
    cases label with
    | none => contradiction
    | some label => exact lift
  have trace := iterate_map_some (cutArcMounted phase second) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem cutArcMountedTapes (port : Fin 32) (word second : List CutArcSymbol)
    (active : Fin 32 → List CutArcSymbol) (shape : ∀ i, active i = if i = port then word else []) :
    StackIndexEmbedding.tapesAt cutArcChildSlots active (cutArcTapes {second := second}) =
      Function.update (cutArcTapes {second := second}) (cutArcChildSlots port) word := by
  funext i
  by_cases used : ∃ j, cutArcChildSlots j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = port
    · subst j; simp
    · rw [Function.update_of_ne (cutArcChildSlots.injective.ne equal),ite_eq_right equal,cutArcPassiveTape _ _ j.isLt]
  · have outside : ∀ j, cutArcChildSlots j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem cutArcBoundary (phase : CutArcPhase) (label : CutArcLabel) (second : List CutArcSymbol)
    (words : CutArcWords) (port : Fin 32) (word : List CutArcSymbol) (c : CutArcChild.Cfg)
    (labelEq : ((cutArcChildTag phase).returningConfiguration (.inspect phase) c).l = some label)
    (registerEq : c.var = CutArcChild.initialState)
    (tapesEq : ∀ i, (c.stk i).map id = if i = port then word else [])
    (wordAt : Function.update (cutArcTapes {second := second}) (cutArcChildSlots port) word = cutArcTapes words) :
    cutArcMounted phase second c = cutArcCfg (some label) words := by
  change (⟨((cutArcChildTag phase).returningConfiguration (.inspect phase) c).l,(none,c.var),
    StackIndexEmbedding.tapesAt cutArcChildSlots (fun i => (c.stk i).map id) (cutArcTapes {second := second})⟩ :
    steinerUnaryCutArcMachine.Cfg) = _
  rw [labelEq,registerEq,cutArcMountedTapes port word second _ tapesEq,wordAt]
  rfl

private noncomputable def cutArcChildRun (phase : CutArcPhase) (second : List CutArcSymbol)
    {input output : List CutArcSymbol} {time : ℕ} (run : TM2OutputsInTime CutArcChild input (some output) time) :
    CutArcRun (cutArcCfg (some (cutArcChildStart phase)) {input := input,second := second})
      (cutArcCfg (some (.inspect phase)) {answer := output,second := second}) time := by
  have beginChild := cutArcBoundary phase (cutArcChildStart phase) second {input := input,second := second} 5 input
    (initList CutArcChild input) rfl rfl (by
      intro i
      rw [List.map_id]
      rfl) (cutArcWrite {second := second} .input input)
  have done := cutArcBoundary phase (.inspect phase) second {answer := output,second := second} 0 output
    (haltList CutArcChild output) rfl rfl (by
      intro i
      rw [List.map_id]
      rfl) (cutArcWrite {second := second} .answer output)
  have lifted := cutArcMountRun phase second run
  rw [beginChild,done] at lifted
  exact lifted

private theorem cutArcEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private theorem cutArcPathWordLength {n : ℕ} (path : List (Fin n × Fin n)) :
    (encodeSteinerUnaryArcRows (path.map steinerUnaryArcValues)).length ≤ 2*n*path.length := by
  induction path with
  | nil => simp [encodeSteinerUnaryArcRows,encodeSteinerUnaryEndpointValues]
  | cons arc path ih =>
    obtain ⟨a,b⟩ := arc
    have aFits := a.isLt
    have bFits := b.isLt
    simp only [List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,List.length_append,
      List.length_replicate,List.length_cons,Nat.mul_succ]
    omega

private theorem cutArcAnswerLength {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) (size : ℕ)
    (verticesFit : n ≤ size) :
    (steinerUnaryGraphShortestPathAnswer rows source target).length ≤ 2*size*size+1 := by
  rcases steinerUnaryGraphShortestPathAnswer_spec rows source target with ⟨empty,_⟩ | ⟨path,shape,walk,length,_⟩
  · rw [empty]
    exact Nat.zero_le _
  · have pathFits : path.length ≤ size := by
      rw [length]
      exact ((hops_spec walk.1.reachable).1.trans (by simpa only [Fintype.card_fin] using verticesFit))
    have wordsFit := (cutArcPathWordLength path).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 verticesFit) pathFits)
    rw [shape]
    simpa only [encodeSteinerUnaryScoredPathAnswer,List.length_cons,List.length_map] using Nat.succ_le_succ wordsFit

/-- Pay for both graph queries, the two copies, and both discarded path words. -/
noncomputable def steinerUnaryCutArcTime (size : ℕ) : ℕ :=
  2*steinerUnaryGraphShortestPathMachine_polytime.time.eval size+3*size+2*(2*size*size)+9

/-- The two exact native graph searches return the cut decision from the original input frame. -/
noncomputable def steinerUnaryCutArcMachine_run {n : ℕ} (rows : List (Fin n × Fin n)) (source : Fin n) (edge : Fin n × Fin n) :
    let input := encodeSteinerUnaryCutArc rows source edge
    TM2OutputsInTime steinerUnaryCutArcMachine input (some (steinerUnaryCutArcAnswer rows source edge))
      (steinerUnaryCutArcTime input.length) := by
  let Q := encodeSteinerUnaryCutArc rows source edge
  let X := Q.length
  let T := cutArcKey edge.1.val
  let H := cutArcKey edge.2.val
  let G := cutArcGraph rows
  let C := cutArcKey source.val++G
  let U := encodeSteinerUnaryGraphShortestPath rows source edge.1
  let V := encodeSteinerUnaryGraphShortestPath rows source edge.2
  let A := steinerUnaryGraphShortestPathAnswer rows source edge.1
  let B := steinerUnaryGraphShortestPathAnswer rows source edge.2
  let p := steinerUnaryGraphShortestPathMachine_polytime.time
  let reached := !A.isEmpty
  have ushape : U = T++C := cutArcQuery rows source edge.1
  have vshape : V = H++C := cutArcQuery rows source edge.2
  have qsize : X = T.length+H.length+C.length := by
    change (T++(H++C)).length = _
    simp only [List.length_append,Nat.add_assoc]
  have vertices : n ≤ X := by
    have graphSize : n ≤ G.length := by
      simp only [G,cutArcGraph,encodeSteinerUnaryGraphHopCodes,List.length_map,encodeSteinerUnaryGraphQueryFrame,
        List.length_append,encodeSteinerUnaryArcEnumerationInput,List.length_replicate]
      omega
    have commonSize : G.length ≤ C.length := by
      simp only [C,List.length_append]
      exact Nat.le_add_left _ _
    omega
  have ufit : U.length ≤ X := by rw [ushape,List.length_append]; omega
  have vfit : V.length ≤ X := by rw [vshape,List.length_append]; omega
  have tailFits (word : List CutArcSymbol) : word.tail.length ≤ word.length := by
    cases word with
    | nil => exact le_rfl
    | cons _ rest => exact Nat.le_succ rest.length
  have aFits := (tailFits A).trans (cutArcAnswerLength rows source edge.1 X vertices)
  have bFits := (tailFits B).trans (cutArcAnswerLength rows source edge.2 X vertices)
  have uTime := cutArcEvalMono p ufit
  have vTime := cutArcEvalMono p vfit
  change p.eval U.length ≤ p.eval X at uTime
  change p.eval V.length ≤ p.eval X at vTime
  have prepare : CutArcRun (initList steinerUnaryCutArcMachine Q)
      (cutArcCfg (some (cutArcChildStart .first)) {input := U,second := V.reverse}) (2*X+2) := by
    rw [ushape,vshape]
    exact cutArcPrepare edge.1.val edge.2.val C
  have tailQuery := steinerUnaryGraphShortestPathMachine_polytime.outputsFun ⟨n,rows,source,edge.1⟩
  have headQuery := steinerUnaryGraphShortestPathMachine_polytime.outputsFun ⟨n,rows,source,edge.2⟩
  change TM2OutputsInTime CutArcChild (U.map id) (some (A.map id)) (p.eval U.length) at tailQuery
  change TM2OutputsInTime CutArcChild (V.map id) (some (B.map id)) (p.eval V.length) at headQuery
  simp only [List.map_id] at tailQuery headQuery
  have tailRun := cutArcChildRun .first V.reverse tailQuery
  have tailRead := cutArcOne (cutArcInspect .first A {second := V.reverse})
  have next := cutArcNextQuery reached A.tail V
  have headRun := cutArcChildRun (.second reached) [] headQuery
  have headRead := cutArcOne (cutArcInspect (.second reached) B {})
  simp only [cutArcAfterAnswer,Bool.not_not] at headRead
  have finish := cutArcFinish (reached && B.isEmpty) B.tail
  have preparedSecond := cutArcThen (cutArcThen (cutArcThen prepare tailRun) tailRead) next
  have all := cutArcThen (cutArcThen (cutArcThen preparedSecond headRun) headRead) finish
  change TM2OutputsInTime steinerUnaryCutArcMachine Q (some (steinerUnaryCutArcAnswer rows source edge)) (steinerUnaryCutArcTime X)
  apply cutArcWithin all
  change 2*X+2+p.eval U.length+1+(A.tail.length+V.length+2)+p.eval V.length+1+(B.tail.length+1) ≤
    2*p.eval X+3*X+2*(2*X*X)+9
  omega

/-- Two searches and shared graph copies have one polynomial transition bound. -/
noncomputable def steinerUnaryCutArcMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × Fin n × (Fin n × Fin n) =>
        encodeSteinerUnaryCutArc input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryCutArcAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryCutArcMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2*steinerUnaryGraphShortestPathMachine_polytime.time+Polynomial.C 3*Polynomial.X+
    Polynomial.C 2*(Polynomial.C 2*Polynomial.X*Polynomial.X)+Polynomial.C 9
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,steinerUnaryCutArcTime] using steinerUnaryCutArcMachine_run input.2.1 input.2.2.1 input.2.2.2

/-- The two candidate keys can be prepended to a saved search-source and graph frame. -/
theorem encodeSteinerUnaryCutArc_eq {n : ℕ} (rows : List (Fin n × Fin n)) (source : Fin n) (edge : Fin n × Fin n) :
    encodeSteinerUnaryCutArc rows source edge =
      (encodeSteinerUnaryRoundPriorVector [edge.1.val,edge.2.val,source.val]).map (Sum.inr ∘ Sum.inr)++
        (encodeSteinerUnaryGraphHopCodes rows).map (Sum.inr ∘ Sum.inr) := by
  simp only [encodeSteinerUnaryCutArc,cutArcKey,cutArcTally,cutArcEnd,cutArcGraph,encodeSteinerUnaryRoundPriorVector,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.map_replicate,List.map_singleton,List.append_assoc]
  rfl

end OnlineReachabilityPreservers
