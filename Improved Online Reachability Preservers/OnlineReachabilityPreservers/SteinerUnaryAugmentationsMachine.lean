import OnlineReachabilityPreservers.SteinerUnaryAugmentOnceMachine

/-! Repeat the native residual augmentation at a supplied unary budget. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev AugmentLoopSymbol := SteinerGraphSeedStartSymbol
private abbrev AugmentLoopChild := steinerUnaryAugmentOnceMachine
private instance : Fintype AugmentLoopChild.Λ := AugmentLoopChild.ΛFin
private instance : Fintype AugmentLoopChild.σ := AugmentLoopChild.σFin

private def augmentLoopTally : AugmentLoopSymbol := steinerGraphSeedWordSymbol (some true)
private def augmentLoopEnd : AugmentLoopSymbol := steinerGraphSeedWordSymbol none
private def augmentLoopKey (value : ℕ) : List AugmentLoopSymbol := List.replicate value augmentLoopTally++[augmentLoopEnd]

/-- The fuel delimiter precedes the demand and its original signed flow table. -/
def encodeSteinerUnaryAugmentations {n : ℕ} (fuel : ℕ) (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) : List AugmentLoopSymbol :=
  augmentLoopKey fuel++encodeSteinerUnaryAugmentOnce rows source target

/-- Encode the exact number of successful steps followed by the resulting table. -/
def steinerUnaryAugmentationsAnswer {n : ℕ} (fuel : ℕ) (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) : List AugmentLoopSymbol :=
  let out := steinerFlowAugmentations source target fuel rows
  augmentLoopKey out.2++encodeSteinerUnaryResidualGraph out.1

private inductive AugmentLoopMove where
  | archiveInitial | packFlow | packKeys | restoreKeys | saveFlow (retry : Bool)
  | clearFuel | clearKeys | writeFlow | writeCount
  deriving DecidableEq, Fintype

private inductive AugmentLoopLabel where
  | fuel | key (source : Bool) | move (part : AugmentLoopMove) | takeFuel | inspect
  | child (label : AugmentLoopChild.Λ)
  deriving Fintype

private inductive AugmentLoopPort where
  | input | answer | fuel | keys | flow | count | keyCopy
  deriving DecidableEq

private def augmentLoopSlot : AugmentLoopPort → Fin 42
  | .input => 3
  | .answer => 0
  | .fuel => 37
  | .keys => 38
  | .flow => 39
  | .count => 40
  | .keyCopy => 41

private abbrev AugmentLoopRegister := Option AugmentLoopSymbol × AugmentLoopChild.σ
private abbrev AugmentLoopCode := StackMachineTag.Program (Fin 42) AugmentLoopSymbol AugmentLoopLabel AugmentLoopRegister

private def augmentLoopInitial : AugmentLoopRegister := (none,AugmentLoopChild.initialState)
private def augmentLoopNext (label : AugmentLoopLabel) : AugmentLoopCode := load (fun _ => augmentLoopInitial) (goto fun _ => label)
private def augmentLoopStop : AugmentLoopCode := load (fun _ => augmentLoopInitial) halt
private def augmentLoopPop (port : AugmentLoopPort) (rest : AugmentLoopCode) : AugmentLoopCode :=
  pop (augmentLoopSlot port) (fun _ word => (word,AugmentLoopChild.initialState)) rest

private def augmentLoopKeep (ports : List AugmentLoopPort) (rest : AugmentLoopCode) : AugmentLoopCode :=
  ports.foldr (fun port code => push (augmentLoopSlot port) (fun r => r.1.getD augmentLoopEnd) code) rest

private def augmentLoopChildStart : AugmentLoopLabel := .child AugmentLoopChild.main

private def augmentLoopMoveFrom : AugmentLoopMove → AugmentLoopPort
  | .archiveInitial => .input
  | .packFlow | .writeFlow => .flow
  | .packKeys | .clearKeys => .keys
  | .restoreKeys => .keyCopy
  | .saveFlow _ => .answer
  | .clearFuel => .fuel
  | .writeCount => .count

private def augmentLoopMoveTo : AugmentLoopMove → List AugmentLoopPort
  | .archiveInitial | .saveFlow _ => [.flow]
  | .packFlow => [.input]
  | .packKeys => [.input,.keyCopy]
  | .restoreKeys => [.keys]
  | .clearFuel | .clearKeys => []
  | .writeFlow | .writeCount => [.answer]

private def augmentLoopMoveNext : AugmentLoopMove → Option AugmentLoopLabel
  | .archiveInitial => some .takeFuel
  | .packFlow => some (.move .packKeys)
  | .packKeys => some (.move .restoreKeys)
  | .restoreKeys => some augmentLoopChildStart
  | .saveFlow true => some .takeFuel
  | .saveFlow false => some (.move .clearFuel)
  | .clearFuel => some (.move .clearKeys)
  | .clearKeys => some (.move .writeFlow)
  | .writeFlow => some (.move .writeCount)
  | .writeCount => none

private def augmentLoopMovePrefix : AugmentLoopMove → Option (AugmentLoopPort × AugmentLoopSymbol)
  | .writeFlow => some (.answer,augmentLoopEnd)
  | _ => none

private def augmentLoopMoveEnd (part : AugmentLoopMove) : AugmentLoopCode :=
  let next := (augmentLoopMoveNext part).elim augmentLoopStop augmentLoopNext
  (augmentLoopMovePrefix part).elim next (fun (port,symbol) => push (augmentLoopSlot port) (fun _ => symbol) next)

private def augmentLoopChildTag :
    StackMachineTag AugmentLoopSymbol AugmentLoopSymbol AugmentLoopChild.Λ AugmentLoopLabel
      AugmentLoopChild.σ AugmentLoopRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister r := r.2
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def augmentLoopChildSlots : Fin 37 ↪ Fin 42 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 42 → ℕ) same)

private def augmentLoopChildCode : AugmentLoopLabel →
    StackMachineTag.Program (Fin 37) AugmentLoopSymbol AugmentLoopLabel AugmentLoopRegister
  | .child label => augmentLoopChildTag.returningStatement .inspect (AugmentLoopChild.m label)
  | _ => halt

private def augmentLoopAfterKey (source : Bool) : AugmentLoopLabel :=
  if source then .move .archiveInitial else .key true

private def augmentLoopProgram : AugmentLoopLabel → AugmentLoopCode
  | .fuel => augmentLoopPop .input <|
      branch (fun r => decide (r.1 = some augmentLoopEnd)) (augmentLoopNext (.key false))
        (augmentLoopKeep [.fuel] (augmentLoopNext .fuel))
  | .key source => augmentLoopPop .input <| augmentLoopKeep [.keys] <|
      branch (fun r => decide (r.1 = some augmentLoopEnd))
        (augmentLoopNext (augmentLoopAfterKey source)) (augmentLoopNext (.key source))
  | .move part => augmentLoopPop (augmentLoopMoveFrom part) <|
      branch (fun r => r.1.isSome)
        (augmentLoopKeep (augmentLoopMoveTo part) (augmentLoopNext (.move part))) (augmentLoopMoveEnd part)
  | .takeFuel => augmentLoopPop .fuel <|
      branch (fun r => r.1.isSome) (augmentLoopNext (.move .packFlow)) (augmentLoopNext (.move .clearFuel))
  | .inspect => augmentLoopPop .answer <|
      branch (fun r => decide (r.1 = some (steinerUnaryAugmentOnceFlag true)))
        (push (augmentLoopSlot .count) (fun _ => augmentLoopTally) (augmentLoopNext (.move (.saveFlow true))))
        (augmentLoopNext (.move (.saveFlow false)))
  | .child label => StackIndexEmbedding.statement augmentLoopChildSlots (augmentLoopChildCode (.child label))

/-- Reuse the original demand after each successful native unit step.
The machine stops at failure or when the supplied unary fuel is exhausted. -/
abbrev steinerUnaryAugmentationsMachine : FinTM2 where
  K := Fin 42
  k₀ := 3
  k₁ := 0
  Γ _ := AugmentLoopSymbol
  Λ := AugmentLoopLabel
  main := .fuel
  σ := AugmentLoopRegister
  initialState := augmentLoopInitial
  m := augmentLoopProgram

@[ext]
private structure AugmentLoopWords where
  input : List AugmentLoopSymbol := []
  answer : List AugmentLoopSymbol := []
  fuel : List AugmentLoopSymbol := []
  keys : List AugmentLoopSymbol := []
  flow : List AugmentLoopSymbol := []
  count : List AugmentLoopSymbol := []
  keyCopy : List AugmentLoopSymbol := []

private def augmentLoopGet (words : AugmentLoopWords) : AugmentLoopPort → List AugmentLoopSymbol
  | .input => words.input
  | .answer => words.answer
  | .fuel => words.fuel
  | .keys => words.keys
  | .flow => words.flow
  | .count => words.count
  | .keyCopy => words.keyCopy

private def augmentLoopPut (words : AugmentLoopWords) (port : AugmentLoopPort) (word : List AugmentLoopSymbol) : AugmentLoopWords :=
  match port with
  | .input => {words with input := word}
  | .answer => {words with answer := word}
  | .fuel => {words with fuel := word}
  | .keys => {words with keys := word}
  | .flow => {words with flow := word}
  | .count => {words with count := word}
  | .keyCopy => {words with keyCopy := word}

private def augmentLoopTapes (w : AugmentLoopWords) (i : Fin 42) : List AugmentLoopSymbol :=
  if i = 3 then w.input else if i = 0 then w.answer
  else if i = 37 then w.fuel else if i = 38 then w.keys else if i = 39 then w.flow
  else if i = 40 then w.count else if i = 41 then w.keyCopy else []

private def augmentLoopCfg (label : Option AugmentLoopLabel) (words : AugmentLoopWords) : steinerUnaryAugmentationsMachine.Cfg :=
  ⟨label,augmentLoopInitial,augmentLoopTapes words⟩

private abbrev AugmentLoopRun (a b : steinerUnaryAugmentationsMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryAugmentationsMachine.step a (some b) time

private def augmentLoopOne {a b : steinerUnaryAugmentationsMachine.Cfg}
    (step : steinerUnaryAugmentationsMachine.step a = some b) : AugmentLoopRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def augmentLoopThen {a b c : steinerUnaryAugmentationsMachine.Cfg} {x y : ℕ}
    (first : AugmentLoopRun a b x) (second : AugmentLoopRun b c y) : AugmentLoopRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def augmentLoopWithin {a b : steinerUnaryAugmentationsMachine.Cfg} {x y : ℕ}
    (run : AugmentLoopRun a b x) (fits : x ≤ y) : AugmentLoopRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem augmentLoopRead (words : AugmentLoopWords) (port : AugmentLoopPort) :
    augmentLoopTapes words (augmentLoopSlot port) = augmentLoopGet words port := by
  cases port <;> rfl

private theorem augmentLoopWrite (words : AugmentLoopWords) (port : AugmentLoopPort) (data : List AugmentLoopSymbol) :
    Function.update (augmentLoopTapes words) (augmentLoopSlot port) data =
      augmentLoopTapes (augmentLoopPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem augmentLoopGetPut (words : AugmentLoopWords) (port read : AugmentLoopPort) (data : List AugmentLoopSymbol) :
    augmentLoopGet (augmentLoopPut words port data) read = if read = port then data else augmentLoopGet words read := by
  cases port <;> cases read <;> rfl

private theorem augmentLoopPutPut (words : AugmentLoopWords) (port : AugmentLoopPort)
    (first second : List AugmentLoopSymbol) :
    augmentLoopPut (augmentLoopPut words port first) port second = augmentLoopPut words port second := by
  cases port <;> rfl

private theorem augmentLoopWordsEq {a b : AugmentLoopWords} (equal : ∀ port, augmentLoopGet a port = augmentLoopGet b port) :
    a = b :=
  AugmentLoopWords.ext (equal .input) (equal .answer) (equal .fuel) (equal .keys) (equal .flow) (equal .count) (equal .keyCopy)

private def augmentLoopPrepend (ports : List AugmentLoopPort) (data : List AugmentLoopSymbol)
    (words : AugmentLoopWords) : AugmentLoopWords :=
  ports.foldl (fun ws port => augmentLoopPut ws port (data++augmentLoopGet ws port)) words

private theorem augmentLoopPrependRead (ports : List AugmentLoopPort) (unique : ports.Nodup)
    (data : List AugmentLoopSymbol) (words : AugmentLoopWords) (port : AugmentLoopPort) :
    augmentLoopGet (augmentLoopPrepend ports data words) port =
      if port ∈ ports then data++augmentLoopGet words port else augmentLoopGet words port := by
  induction ports generalizing words with
  | nil => simp [augmentLoopPrepend]
  | cons first rest ih =>
    let next := augmentLoopPut words first (data++augmentLoopGet words first)
    have separate := List.nodup_cons.mp unique
    change augmentLoopGet (augmentLoopPrepend rest data next) port =
      if port ∈ first::rest then data++augmentLoopGet words port else augmentLoopGet words port
    rw [ih separate.2,augmentLoopGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem augmentLoopPrependEmpty (ports : List AugmentLoopPort) (unique : ports.Nodup) (words : AugmentLoopWords) :
    augmentLoopPrepend ports [] words = words := by
  apply augmentLoopWordsEq
  intro port
  simp only [augmentLoopPrependRead ports unique,List.nil_append,ite_self]

private theorem augmentLoopPrependAppend (ports : List AugmentLoopPort) (unique : ports.Nodup)
    (first second : List AugmentLoopSymbol) (words : AugmentLoopWords) :
    augmentLoopPrepend ports first (augmentLoopPrepend ports second words) = augmentLoopPrepend ports (first++second) words := by
  apply augmentLoopWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [augmentLoopPrependRead ports unique,present,List.append_assoc]

private theorem augmentLoopPrependWrite (ports : List AugmentLoopPort) (unique : ports.Nodup)
    (part : AugmentLoopPort) (apart : part ∉ ports) (prefixWord data : List AugmentLoopSymbol) (words : AugmentLoopWords) :
    augmentLoopPrepend ports prefixWord (augmentLoopPut words part data) =
      augmentLoopPut (augmentLoopPrepend ports prefixWord words) part data := by
  apply augmentLoopWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [augmentLoopPrependRead ports unique,augmentLoopGetPut,apart]
  · simp [augmentLoopPrependRead ports unique,augmentLoopGetPut,same]

private theorem augmentLoopKeepStepAux (ports : List AugmentLoopPort) (symbol : AugmentLoopSymbol)
    (rest : AugmentLoopCode) (words : AugmentLoopWords) :
    TM2.stepAux (augmentLoopKeep ports rest)
        (some symbol,AugmentLoopChild.initialState)
        (augmentLoopTapes words) =
      TM2.stepAux rest
        (some symbol,AugmentLoopChild.initialState)
        (augmentLoopTapes (augmentLoopPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (augmentLoopKeep ports rest) _ (Function.update (augmentLoopTapes words) (augmentLoopSlot port)
        (symbol::augmentLoopTapes words (augmentLoopSlot port))) = _
    rw [augmentLoopRead,augmentLoopWrite]
    exact ih _

private theorem augmentLoopMoveUnique (part : AugmentLoopMove) : (augmentLoopMoveTo part).Nodup := by
  cases part <;> decide +revert

private theorem augmentLoopMoveApart (part : AugmentLoopMove) : augmentLoopMoveFrom part ∉ augmentLoopMoveTo part := by
  cases part <;> decide +revert

private def augmentLoopFinalWords (part : AugmentLoopMove) (words : AugmentLoopWords) : AugmentLoopWords :=
  (augmentLoopMovePrefix part).elim words fun (port,symbol) => augmentLoopPut words port (symbol::augmentLoopGet words port)

private theorem augmentLoopMoveOne (part : AugmentLoopMove) (symbol : AugmentLoopSymbol) (tail : List AugmentLoopSymbol)
    (words : AugmentLoopWords) :
    steinerUnaryAugmentationsMachine.step
      (augmentLoopCfg (some (.move part)) (augmentLoopPut words (augmentLoopMoveFrom part) (symbol::tail))) =
      some (augmentLoopCfg (some (.move part))
        (augmentLoopPut (augmentLoopPrepend (augmentLoopMoveTo part) [symbol] words) (augmentLoopMoveFrom part) tail)) := by
  change some (TM2.stepAux (augmentLoopProgram (.move part)) augmentLoopInitial
    (augmentLoopTapes (augmentLoopPut words (augmentLoopMoveFrom part) (symbol::tail)))) = _
  simp only [augmentLoopProgram,augmentLoopPop,TM2.stepAux,augmentLoopRead,augmentLoopGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,augmentLoopWrite,augmentLoopPutPut]
  rw [augmentLoopKeepStepAux,augmentLoopPrependWrite _ (augmentLoopMoveUnique part) _ (augmentLoopMoveApart part)]
  rfl

private theorem augmentLoopMoveLast (part : AugmentLoopMove) (words : AugmentLoopWords) :
    steinerUnaryAugmentationsMachine.step
      (augmentLoopCfg (some (.move part)) (augmentLoopPut words (augmentLoopMoveFrom part) [])) =
      some (augmentLoopCfg (augmentLoopMoveNext part) (augmentLoopFinalWords part (augmentLoopPut words (augmentLoopMoveFrom part) []))) := by
  change some (TM2.stepAux (augmentLoopProgram (.move part)) augmentLoopInitial
    (augmentLoopTapes (augmentLoopPut words (augmentLoopMoveFrom part) []))) = _
  simp only [augmentLoopProgram,augmentLoopPop,TM2.stepAux,augmentLoopRead,augmentLoopGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,augmentLoopWrite,augmentLoopPutPut]
  unfold augmentLoopMoveEnd augmentLoopFinalWords
  cases chosen : augmentLoopMovePrefix part with
  | none => cases augmentLoopMoveNext part <;> rfl
  | some pair =>
    obtain ⟨port,symbol⟩ := pair
    change some (TM2.stepAux ((augmentLoopMoveNext part).elim augmentLoopStop augmentLoopNext) augmentLoopInitial
      (Function.update _ _ _)) = _
    rw [augmentLoopWrite]
    simp only [augmentLoopRead]
    cases augmentLoopMoveNext part <;> rfl

private def augmentLoopMove (part : AugmentLoopMove) (word : List AugmentLoopSymbol) (words : AugmentLoopWords) :
    AugmentLoopRun (augmentLoopCfg (some (.move part)) (augmentLoopPut words (augmentLoopMoveFrom part) word))
      (augmentLoopCfg (augmentLoopMoveNext part) (augmentLoopFinalWords part (augmentLoopPut
        (augmentLoopPrepend (augmentLoopMoveTo part) word.reverse words) (augmentLoopMoveFrom part) []))) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,augmentLoopPrependEmpty _ (augmentLoopMoveUnique part)]
    exact augmentLoopOne (augmentLoopMoveLast part words)
  | cons symbol word ih =>
    have first := augmentLoopOne (augmentLoopMoveOne part symbol word words)
    have all := augmentLoopThen first (ih (augmentLoopPrepend (augmentLoopMoveTo part) [symbol] words))
    rw [augmentLoopPrependAppend _ (augmentLoopMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem augmentLoopKeyStep (source last : Bool) (word : List AugmentLoopSymbol) (words : AugmentLoopWords) :
    let symbol := if last then augmentLoopEnd else augmentLoopTally
    steinerUnaryAugmentationsMachine.step (augmentLoopCfg (some (.key source)) {words with input := symbol::word}) =
      some (augmentLoopCfg (some (if last then augmentLoopAfterKey source else .key source))
        {words with input := word,keys := symbol::words.keys}) := by
  cases last with
  | false =>
    change some (⟨some (.key source),augmentLoopInitial,Function.update (Function.update
      (augmentLoopTapes {words with input := augmentLoopTally::word}) (augmentLoopSlot .input) word)
      (augmentLoopSlot .keys) (augmentLoopTally::words.keys)⟩ : steinerUnaryAugmentationsMachine.Cfg) = _
    rw [augmentLoopWrite,augmentLoopWrite]
    rfl
  | true =>
    change some (⟨some (augmentLoopAfterKey source),augmentLoopInitial,Function.update (Function.update
      (augmentLoopTapes {words with input := augmentLoopEnd::word}) (augmentLoopSlot .input) word)
      (augmentLoopSlot .keys) (augmentLoopEnd::words.keys)⟩ : steinerUnaryAugmentationsMachine.Cfg) = _
    rw [augmentLoopWrite,augmentLoopWrite]
    rfl

private theorem augmentLoopKeySucc (value : ℕ) : augmentLoopKey (value+1) = augmentLoopTally::augmentLoopKey value := by
  simp only [augmentLoopKey,List.replicate_succ,List.cons_append]

private theorem augmentLoopKeyLength (value : ℕ) : (augmentLoopKey value).length = value+1 := by
  simp only [augmentLoopKey,List.length_append,List.length_replicate,List.length_singleton]

private def augmentLoopReadKey (source : Bool) (value : ℕ) (word : List AugmentLoopSymbol) (words : AugmentLoopWords) :
    AugmentLoopRun (augmentLoopCfg (some (.key source)) {words with input := augmentLoopKey value++word})
      (augmentLoopCfg (some (augmentLoopAfterKey source))
        {words with input := word,keys := (augmentLoopKey value).reverse++words.keys}) (value+1) := by
  induction value generalizing words with
  | zero => exact augmentLoopOne (augmentLoopKeyStep source true word words)
  | succ value ih =>
    have first := augmentLoopOne (augmentLoopKeyStep source false (augmentLoopKey value++word) words)
    have tail := ih {words with keys := augmentLoopTally::words.keys}
    have all := augmentLoopThen first tail
    simpa only [augmentLoopKeySucc,Bool.false_eq_true,ite_false,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append,Nat.add_comm] using all

private theorem augmentLoopInit (word : List AugmentLoopSymbol) :
    initList steinerUnaryAugmentationsMachine word = augmentLoopCfg (some .fuel) {input := word} := by
  apply congrArg (fun stk : Fin 42 → List AugmentLoopSymbol =>
    (⟨some .fuel,augmentLoopInitial,stk⟩ : steinerUnaryAugmentationsMachine.Cfg))
  funext i
  simp [steinerUnaryAugmentationsMachine,augmentLoopTapes]

private theorem augmentLoopHalt (word : List AugmentLoopSymbol) :
    haltList steinerUnaryAugmentationsMachine word = augmentLoopCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 42 → List AugmentLoopSymbol =>
    (⟨none,augmentLoopInitial,stk⟩ : steinerUnaryAugmentationsMachine.Cfg))
  funext i
  by_cases out : i = 0
  · subst i; rfl
  · simp [steinerUnaryAugmentationsMachine,augmentLoopTapes,out]

private theorem augmentLoopFuelStep (last : Bool) (word : List AugmentLoopSymbol) (words : AugmentLoopWords) :
    let symbol := if last then augmentLoopEnd else augmentLoopTally
    steinerUnaryAugmentationsMachine.step (augmentLoopCfg (some .fuel) {words with input := symbol::word}) =
      some (augmentLoopCfg (some (if last then .key false else .fuel))
        {words with input := word,fuel := if last then words.fuel else symbol::words.fuel}) := by
  cases last with
  | false =>
    change some (⟨some .fuel,augmentLoopInitial,Function.update (Function.update
      (augmentLoopTapes {words with input := augmentLoopTally::word}) (augmentLoopSlot .input) word)
      (augmentLoopSlot .fuel) (augmentLoopTally::words.fuel)⟩ : steinerUnaryAugmentationsMachine.Cfg) = _
    rw [augmentLoopWrite,augmentLoopWrite]
    rfl
  | true =>
    change some (⟨some (.key false),augmentLoopInitial,Function.update
      (augmentLoopTapes {words with input := augmentLoopEnd::word}) (augmentLoopSlot .input) word⟩ :
      steinerUnaryAugmentationsMachine.Cfg) = _
    rw [augmentLoopWrite]
    rfl

private def augmentLoopReadFuel (fuel : ℕ) (word : List AugmentLoopSymbol) (words : AugmentLoopWords) :
    AugmentLoopRun (augmentLoopCfg (some .fuel) {words with input := augmentLoopKey fuel++word})
      (augmentLoopCfg (some (.key false))
        {words with input := word,fuel := (List.replicate fuel augmentLoopTally).reverse++words.fuel}) (fuel+1) := by
  induction fuel generalizing words with
  | zero => exact augmentLoopOne (augmentLoopFuelStep true word words)
  | succ fuel ih =>
    have first := augmentLoopOne (augmentLoopFuelStep false (augmentLoopKey fuel++word) words)
    have rest := ih {words with fuel := augmentLoopTally::words.fuel}
    simpa only [augmentLoopKeySucc,List.replicate_succ,Bool.false_eq_true,ite_false,List.cons_append,
      List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,Nat.add_comm] using augmentLoopThen first rest

private theorem augmentLoopTake (word : List AugmentLoopSymbol) (words : AugmentLoopWords) :
    steinerUnaryAugmentationsMachine.step (augmentLoopCfg (some .takeFuel) {words with fuel := word}) =
      some (augmentLoopCfg (some (if word.isEmpty then .move .clearFuel else .move .packFlow))
        {words with fuel := word.tail}) := by
  cases word <;>
    change some (⟨some (.move _),augmentLoopInitial,Function.update (augmentLoopTapes {words with fuel := _})
      (augmentLoopSlot .fuel) _⟩ : steinerUnaryAugmentationsMachine.Cfg) = _ <;>
    rw [augmentLoopWrite] <;> rfl

private theorem augmentLoopInspect (success : Bool) (flow : List AugmentLoopSymbol) (words : AugmentLoopWords) :
    steinerUnaryAugmentationsMachine.step (augmentLoopCfg (some .inspect)
      {words with answer := steinerUnaryAugmentOnceFlag success::flow}) =
      some (augmentLoopCfg (some (.move (.saveFlow success)))
        {words with answer := flow,count := if success then augmentLoopTally::words.count else words.count}) := by
  cases success with
  | false =>
    change some (⟨some (.move (.saveFlow false)),augmentLoopInitial,Function.update
      (augmentLoopTapes {words with answer := steinerUnaryAugmentOnceFlag false::flow}) (augmentLoopSlot .answer) flow⟩ :
      steinerUnaryAugmentationsMachine.Cfg) = _
    rw [augmentLoopWrite]
    rfl
  | true =>
    change some (⟨some (.move (.saveFlow true)),augmentLoopInitial,Function.update (Function.update
      (augmentLoopTapes {words with answer := steinerUnaryAugmentOnceFlag true::flow}) (augmentLoopSlot .answer) flow)
      (augmentLoopSlot .count) (augmentLoopTally::words.count)⟩ : steinerUnaryAugmentationsMachine.Cfg) = _
    rw [augmentLoopWrite,augmentLoopWrite]
    rfl

private def augmentLoopSaved (keys : List AugmentLoopSymbol) (fuel count : ℕ) : AugmentLoopWords :=
  {keys := keys.reverse,fuel := List.replicate fuel augmentLoopTally,count := List.replicate count augmentLoopTally}

private def augmentLoopReady (keys : List AugmentLoopSymbol) (fuel count : ℕ) (flow : List AugmentLoopSymbol) : AugmentLoopWords :=
  {augmentLoopSaved keys fuel count with flow := flow.reverse}

private def augmentLoopKeys {n : ℕ} (source target : Fin n) : List AugmentLoopSymbol :=
  augmentLoopKey target.val++augmentLoopKey source.val

private theorem augmentLoopDemand {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n) :
    encodeSteinerUnaryAugmentOnce rows source target = augmentLoopKeys source target++encodeSteinerUnaryResidualGraph rows := by
  rw [encodeSteinerUnaryAugmentOnce_eq]
  simp only [augmentLoopKeys,augmentLoopKey,augmentLoopEnd,augmentLoopTally,encodeSteinerUnaryRoundPriorVector,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.map_replicate,List.map_singleton]
  rfl

private def augmentLoopPrepare {n : ℕ} (fuel : ℕ) (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) :
    let input := encodeSteinerUnaryAugmentations fuel rows source target
    let flow := encodeSteinerUnaryResidualGraph rows
    AugmentLoopRun (initList steinerUnaryAugmentationsMachine input)
      (augmentLoopCfg (some .takeFuel) (augmentLoopReady (augmentLoopKeys source target) fuel 0 flow)) (input.length+1) := by
  let T := augmentLoopKey target.val
  let S := augmentLoopKey source.val
  let F := encodeSteinerUnaryResidualGraph rows
  let fuelWord := List.replicate fuel augmentLoopTally
  have readFuel := augmentLoopReadFuel fuel (T++(S++F)) {}
  have readTarget := augmentLoopReadKey false target.val (S++F) {fuel := fuelWord}
  have readSource := augmentLoopReadKey true source.val F {fuel := fuelWord,keys := T.reverse}
  have archive := augmentLoopMove .archiveInitial F {fuel := fuelWord,keys := S.reverse++T.reverse}
  simp only [List.reverse_replicate,List.append_nil] at readFuel
  simp only [augmentLoopAfterKey,Bool.false_eq_true,ite_false,ite_true,List.append_nil] at readTarget readSource
  simp only [augmentLoopMoveFrom,augmentLoopMoveTo,augmentLoopMoveNext,augmentLoopFinalWords,augmentLoopMovePrefix,
    Option.elim_none,augmentLoopPut,augmentLoopGet,augmentLoopPrepend,List.foldl_cons,List.foldl_nil,List.append_nil] at archive
  have all := augmentLoopThen (augmentLoopThen (augmentLoopThen readFuel readTarget) readSource) archive
  change AugmentLoopRun (initList steinerUnaryAugmentationsMachine (encodeSteinerUnaryAugmentations fuel rows source target))
    (augmentLoopCfg (some .takeFuel) (augmentLoopReady (augmentLoopKeys source target) fuel 0 F)) _
  rw [augmentLoopInit,encodeSteinerUnaryAugmentations,augmentLoopDemand]
  simp only [augmentLoopReady,augmentLoopSaved,augmentLoopKeys,List.reverse_append,List.append_assoc]
  apply augmentLoopWithin all
  change fuel+1+(target.val+1)+(source.val+1)+(F.length+1) ≤ (augmentLoopKey fuel++(T++(S++F))).length+1
  simp only [T,S,List.length_append,augmentLoopKeyLength]
  omega

private def augmentLoopPack (keys flow : List AugmentLoopSymbol) (fuel count : ℕ) :
    AugmentLoopRun (augmentLoopCfg (some (.move .packFlow)) (augmentLoopReady keys fuel count flow))
      (augmentLoopCfg (some augmentLoopChildStart) {augmentLoopSaved keys fuel count with input := keys++flow})
      (flow.length+2*keys.length+3) := by
  let saved := augmentLoopSaved keys fuel count
  have packFlow := augmentLoopMove .packFlow flow.reverse saved
  have packKeys := augmentLoopMove .packKeys keys.reverse {saved with input := flow}
  have restore := augmentLoopMove .restoreKeys keys {saved with keys := [],input := keys++flow}
  simp only [augmentLoopMoveFrom,augmentLoopMoveTo,augmentLoopMoveNext,augmentLoopFinalWords,augmentLoopMovePrefix,
    Option.elim_none,augmentLoopPut,augmentLoopGet,augmentLoopPrepend,saved,augmentLoopSaved,List.foldl_cons,List.foldl_nil,List.append_nil,
    List.reverse_reverse,List.length_reverse] at packFlow packKeys restore
  apply augmentLoopWithin (augmentLoopThen (augmentLoopThen packFlow packKeys) restore)
  omega

private def augmentLoopSave (retry : Bool) (keys flow : List AugmentLoopSymbol) (fuel count : ℕ) :
    AugmentLoopRun (augmentLoopCfg (some (.move (.saveFlow retry))) {augmentLoopSaved keys fuel count with answer := flow})
      (augmentLoopCfg (some (if retry then .takeFuel else .move .clearFuel)) (augmentLoopReady keys fuel count flow)) (flow.length+1) := by
  have run := augmentLoopMove (.saveFlow retry) flow (augmentLoopSaved keys fuel count)
  cases retry <;>
    simpa only [augmentLoopMoveFrom,augmentLoopMoveTo,augmentLoopMoveNext,augmentLoopFinalWords,augmentLoopMovePrefix,
      Option.elim_none,augmentLoopPut,augmentLoopGet,augmentLoopPrepend,augmentLoopReady,augmentLoopSaved,List.foldl_cons,
      List.foldl_nil,List.append_nil,Bool.false_eq_true,ite_false,ite_true] using run

private def augmentLoopFinish (keys flow : List AugmentLoopSymbol) (fuel count : ℕ) :
    AugmentLoopRun (augmentLoopCfg (some (.move .clearFuel)) (augmentLoopReady keys fuel count flow))
      (haltList steinerUnaryAugmentationsMachine (augmentLoopKey count++flow)) (fuel+keys.length+flow.length+count+4) := by
  let meter := List.replicate fuel augmentLoopTally
  let sent := List.replicate count augmentLoopTally
  have clearFuel := augmentLoopMove .clearFuel meter (augmentLoopReady keys fuel count flow)
  have clearKeys := augmentLoopMove .clearKeys keys.reverse (augmentLoopReady keys 0 count flow)
  have writeFlow := augmentLoopMove .writeFlow flow.reverse (augmentLoopReady [] 0 count flow)
  have writeCount := augmentLoopMove .writeCount sent {answer := augmentLoopEnd::flow}
  simp only [augmentLoopMoveFrom,augmentLoopMoveTo,augmentLoopMoveNext,augmentLoopFinalWords,augmentLoopMovePrefix,
    Option.elim_none,Option.elim_some,augmentLoopPut,augmentLoopGet,augmentLoopPrepend,augmentLoopReady,augmentLoopSaved,
    List.foldl_nil,List.foldl_cons,List.append_nil,List.reverse_nil,List.replicate_zero,List.reverse_reverse,
    List.length_reverse] at clearFuel clearKeys writeFlow writeCount
  simp only [sent,List.reverse_replicate,List.length_replicate] at writeCount
  have all := augmentLoopThen (augmentLoopThen (augmentLoopThen clearFuel clearKeys) writeFlow) writeCount
  rw [augmentLoopHalt]
  simp only [augmentLoopKey,List.append_assoc,List.singleton_append]
  apply augmentLoopWithin all
  simp only [meter,List.length_replicate]
  omega

private theorem augmentLoopPassiveTape (keys : List AugmentLoopSymbol) (fuel count : ℕ) (i : Fin 42) (below : i.val < 37) :
    augmentLoopTapes (augmentLoopSaved keys fuel count) i = [] := by
  have apart (j : Fin 42) (above : 37 ≤ j.val) : i ≠ j := by
    intro same; subst j; omega
  simp only [augmentLoopTapes,augmentLoopSaved,apart 37 (by decide),apart 38 (by decide),apart 39 (by decide),
    apart 40 (by decide),apart 41 (by decide),ite_false,ite_self]

private noncomputable def augmentLoopMounted (keys : List AugmentLoopSymbol) (fuel count : ℕ) (c : AugmentLoopChild.Cfg) :
    steinerUnaryAugmentationsMachine.Cfg :=
  StackIndexEmbedding.configuration augmentLoopChildSlots (augmentLoopTapes (augmentLoopSaved keys fuel count))
    (augmentLoopChildTag.returningConfiguration .inspect c)

private noncomputable def augmentLoopMountRun (keys : List AugmentLoopSymbol) (fuel count : ℕ)
    {a b : AugmentLoopChild.Cfg} {time : ℕ} (run : EvalsToInTime AugmentLoopChild.step a (some b) time) :
    AugmentLoopRun (augmentLoopMounted keys fuel count a) (augmentLoopMounted keys fuel count b) time := by
  have move {c d : AugmentLoopChild.Cfg} (step : AugmentLoopChild.step c = some d) :
      steinerUnaryAugmentationsMachine.step (augmentLoopMounted keys fuel count c) =
        some (augmentLoopMounted keys fuel count d) := by
    have ret := augmentLoopChildTag.step_embedded_return .inspect (host := augmentLoopChildCode) (fun _ => rfl) step
    have lift := StackIndexEmbedding.step_on augmentLoopChildSlots (base := augmentLoopChildCode)
      (augmentLoopTapes (augmentLoopSaved keys fuel count)) (augmentLoopChildTag.returningConfiguration .inspect c)
    rw [ret] at lift
    rcases c with ⟨label,state,stk⟩
    cases label with
    | none => contradiction
    | some label => exact lift
  have trace := iterate_map_some (augmentLoopMounted keys fuel count) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem augmentLoopMountedTapes (port : Fin 37) (word keys : List AugmentLoopSymbol) (fuel count : ℕ)
    (active : Fin 37 → List AugmentLoopSymbol) (shape : ∀ i, active i = if i = port then word else []) :
    let saved := augmentLoopTapes (augmentLoopSaved keys fuel count)
    StackIndexEmbedding.tapesAt augmentLoopChildSlots active saved =
      Function.update saved (augmentLoopChildSlots port) word := by
  dsimp only
  funext i
  by_cases used : ∃ j, augmentLoopChildSlots j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = port
    · subst j; simp
    · rw [Function.update_of_ne (augmentLoopChildSlots.injective.ne equal),ite_eq_right equal,
        augmentLoopPassiveTape _ _ _ _ j.isLt]
  · have outside : ∀ j, augmentLoopChildSlots j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem augmentLoopBoundary (label : AugmentLoopLabel) (keys : List AugmentLoopSymbol) (fuel count : ℕ)
    (words : AugmentLoopWords) (port : Fin 37) (word : List AugmentLoopSymbol) (c : AugmentLoopChild.Cfg)
    (labelEq : (augmentLoopChildTag.returningConfiguration .inspect c).l = some label)
    (registerEq : c.var = AugmentLoopChild.initialState)
    (tapesEq : ∀ i, (c.stk i).map id = if i = port then word else [])
    (wordAt : Function.update (augmentLoopTapes (augmentLoopSaved keys fuel count))
      (augmentLoopChildSlots port) word = augmentLoopTapes words) :
    augmentLoopMounted keys fuel count c = augmentLoopCfg (some label) words := by
  change (⟨(augmentLoopChildTag.returningConfiguration .inspect c).l,(none,c.var),
    StackIndexEmbedding.tapesAt augmentLoopChildSlots (fun i => (c.stk i).map id)
      (augmentLoopTapes (augmentLoopSaved keys fuel count))⟩ : steinerUnaryAugmentationsMachine.Cfg) = _
  rw [labelEq,registerEq,augmentLoopMountedTapes port word keys fuel count _ tapesEq,wordAt]
  rfl

private noncomputable def augmentLoopChildRun (keys : List AugmentLoopSymbol) (fuel count : ℕ)
    {input output : List AugmentLoopSymbol} {time : ℕ} (run : TM2OutputsInTime AugmentLoopChild input (some output) time) :
    AugmentLoopRun (augmentLoopCfg (some augmentLoopChildStart) {augmentLoopSaved keys fuel count with input := input})
      (augmentLoopCfg (some .inspect) {augmentLoopSaved keys fuel count with answer := output}) time := by
  let saved := augmentLoopSaved keys fuel count
  have beginChild := augmentLoopBoundary augmentLoopChildStart keys fuel count {saved with input := input} 3 input
    (initList AugmentLoopChild input) rfl rfl (by
      intro i
      rw [List.map_id]
      rfl) (augmentLoopWrite saved .input input)
  have done := augmentLoopBoundary .inspect keys fuel count {saved with answer := output} 0 output
    (haltList AugmentLoopChild output) rfl rfl (by
      intro i
      rw [List.map_id]
      rfl) (augmentLoopWrite saved .answer output)
  have lifted := augmentLoopMountRun keys fuel count run
  rw [beginChild,done] at lifted
  exact lifted

private theorem augmentLoopEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private noncomputable def augmentLoopStepTime (maximum : ℕ) : ℕ :=
  steinerUnaryAugmentOnceMachine_polytime.time.eval (2*maximum)+4*maximum+7

private noncomputable def augmentLoopBounded {n : ℕ} (source target : Fin n) (maximum fuel count : ℕ)
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (fuelFits : fuel ≤ maximum)
    (keysFit : (augmentLoopKeys source target).length ≤ maximum)
    (flowBudget : (encodeSteinerUnaryResidualGraph rows).length+fuel*rows.length ≤ maximum) :
    let out := steinerFlowAugmentations source target fuel rows
    AugmentLoopRun (augmentLoopCfg (some .takeFuel)
        (augmentLoopReady (augmentLoopKeys source target) fuel count (encodeSteinerUnaryResidualGraph rows)))
      (haltList steinerUnaryAugmentationsMachine (augmentLoopKey (count+out.2)++encodeSteinerUnaryResidualGraph out.1))
      (fuel*augmentLoopStepTime maximum+(3*maximum+count+6)) := by
  induction fuel generalizing count rows with
  | zero =>
    let K := augmentLoopKeys source target
    let F := encodeSteinerUnaryResidualGraph rows
    let ready := augmentLoopReady K 0 count F
    have take := augmentLoopOne (augmentLoopTake [] ready)
    have all := augmentLoopThen take (augmentLoopFinish K F 0 count)
    change AugmentLoopRun (augmentLoopCfg (some .takeFuel) ready)
      (haltList steinerUnaryAugmentationsMachine (augmentLoopKey (count+0)++F)) _
    rw [Nat.add_zero]
    apply augmentLoopWithin all
    change K.length ≤ maximum at keysFit
    change F.length+0*rows.length ≤ maximum at flowBudget
    change 1+(0+K.length+F.length+count+4) ≤ 0*augmentLoopStepTime maximum+(3*maximum+count+6)
    omega
  | succ fuel ih =>
    let K := augmentLoopKeys source target
    let F := encodeSteinerUnaryResidualGraph rows
    let U := encodeSteinerUnaryAugmentOnce rows source target
    let p := steinerUnaryAugmentOnceMachine_polytime.time
    let saved := augmentLoopSaved K fuel count
    have savedFuel : fuel ≤ maximum := (Nat.le_succ fuel).trans fuelFits
    have keyLength : K.length ≤ maximum := keysFit
    have flowLength : F.length ≤ maximum := Nat.le_trans (Nat.le_add_right _ _) flowBudget
    have demand : U = K++F := augmentLoopDemand rows source target
    have frameFits : U.length ≤ 2*maximum := by
      rw [demand,List.length_append]
      omega
    have timeFits := augmentLoopEvalMono p frameFits
    change p.eval U.length ≤ p.eval (2*maximum) at timeFits
    have take : AugmentLoopRun (augmentLoopCfg (some .takeFuel) (augmentLoopReady K (fuel+1) count F))
        (augmentLoopCfg (some (.move .packFlow)) (augmentLoopReady K fuel count F)) 1 := by
      have step := augmentLoopOne (augmentLoopTake (augmentLoopTally::List.replicate fuel augmentLoopTally)
        (augmentLoopReady K fuel count F))
      simpa only [augmentLoopReady,augmentLoopSaved,List.replicate_succ,List.isEmpty_cons,List.tail_cons,
        Bool.false_eq_true,ite_false] using step
    have pack := augmentLoopPack K F fuel count
    rw [← demand] at pack
    have beginStep := augmentLoopThen take pack
    have one := steinerUnaryAugmentOnceMachine_polytime.outputsFun ⟨n,rows,source,target⟩
    change TM2OutputsInTime AugmentLoopChild (U.map id)
      (some ((steinerUnaryAugmentOnceAnswer rows source target).map id)) (p.eval U.length) at one
    simp only [List.map_id,steinerUnaryAugmentOnceAnswer_path] at one
    dsimp only
    rw [steinerFlowAugmentations]
    cases found : steinerFlowResidualPath rows source target with
    | none =>
      rw [found] at one
      have run := augmentLoopChildRun K fuel count one
      have inspect := augmentLoopOne (augmentLoopInspect false F saved)
      have save := augmentLoopSave false K F fuel count
      have finish := augmentLoopFinish K F fuel count
      have all := augmentLoopThen (augmentLoopThen (augmentLoopThen (augmentLoopThen beginStep run) inspect) save) finish
      simp only [Nat.add_zero]
      apply augmentLoopWithin all
      change 1+(F.length+2*K.length+3)+p.eval U.length+1+(F.length+1)+(fuel+K.length+F.length+count+4) ≤
        (fuel+1)*augmentLoopStepTime maximum+(3*maximum+count+6)
      rw [Nat.succ_mul fuel (augmentLoopStepTime maximum)]
      change _ ≤ fuel*augmentLoopStepTime maximum+(p.eval (2*maximum)+4*maximum+7)+(3*maximum+count+6)
      omega
    | some path =>
      let updated := steinerSignedFlowTableOnRoute path rows
      let result := encodeSteinerUnaryResidualGraph updated
      have growth : result.length ≤ F.length+rows.length := steinerUnaryRouteFlowTableAnswer_length_le path rows
      have sameRows : updated.length = rows.length := by simp only [updated,steinerSignedFlowTableOnRoute,List.length_map]
      have nextBudget : result.length+fuel*updated.length ≤ maximum := by
        rw [sameRows]
        change F.length+(fuel+1)*rows.length ≤ maximum at flowBudget
        rw [Nat.succ_mul] at flowBudget
        omega
      have outputFits : result.length ≤ maximum := (Nat.le_add_right _ _).trans nextBudget
      rw [found] at one
      have run := augmentLoopChildRun K fuel count one
      have inspect := augmentLoopOne (augmentLoopInspect true result saved)
      have save := augmentLoopSave true K result fuel (count+1)
      have more := ih (count+1) updated savedFuel nextBudget
      have all := augmentLoopThen (augmentLoopThen (augmentLoopThen (augmentLoopThen beginStep run) inspect) save) more
      let tail := steinerFlowAugmentations source target fuel updated
      change AugmentLoopRun _
        (haltList steinerUnaryAugmentationsMachine (augmentLoopKey (count+(tail.2+1))++encodeSteinerUnaryResidualGraph tail.1)) _
      rw [show count+(tail.2+1) = count+1+tail.2 by omega]
      apply augmentLoopWithin all
      change 1+(F.length+2*K.length+3)+p.eval U.length+1+(result.length+1)+
        (fuel*augmentLoopStepTime maximum+(3*maximum+(count+1)+6)) ≤
        (fuel+1)*augmentLoopStepTime maximum+(3*maximum+count+6)
      rw [Nat.succ_mul fuel (augmentLoopStepTime maximum)]
      change 1+(F.length+2*K.length+3)+p.eval U.length+1+(result.length+1)+
        (fuel*augmentLoopStepTime maximum+(3*maximum+(count+1)+6)) ≤
        fuel*augmentLoopStepTime maximum+(p.eval (2*maximum)+4*maximum+7)+(3*maximum+count+6)
      omega

/-- Reserve one possible extra bit per row for every supplied unit. The
resulting bound keeps the output frame and success count within the supplied budget. -/
theorem steinerFlowAugmentations_output_bounds {n : ℕ} (fuel : ℕ) (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) :
    let out := steinerFlowAugmentations source target fuel rows
    (encodeSteinerUnaryResidualGraph out.1).length ≤ (encodeSteinerUnaryResidualGraph rows).length+fuel*rows.length ∧
      out.2 ≤ fuel := by
  induction fuel generalizing rows with
  | zero => simp only [steinerFlowAugmentations,Nat.zero_mul,Nat.add_zero,le_refl,and_self]
  | succ fuel ih =>
    dsimp only
    rw [steinerFlowAugmentations]
    cases steinerFlowResidualPath rows source target with
    | none => exact ⟨Nat.le_add_right _ _,Nat.zero_le _⟩
    | some path =>
      let updated := steinerSignedFlowTableOnRoute path rows
      have growth := steinerUnaryRouteFlowTableAnswer_length_le path rows
      change (encodeSteinerUnaryResidualGraph updated).length ≤ (encodeSteinerUnaryResidualGraph rows).length+rows.length at growth
      obtain ⟨len,result⟩ := ih updated
      have cardinality : updated.length = rows.length := by
        simp only [updated,steinerSignedFlowTableOnRoute,List.length_map]
      rw [cardinality] at len
      refine ⟨?_,Nat.succ_le_succ result⟩
      change (encodeSteinerUnaryResidualGraph (steinerFlowAugmentations source target fuel updated).1).length ≤ _
      rw [Nat.succ_mul fuel rows.length]
      omega

/-- Running every requested unit is polynomial in the original unary
fuel, demand keys, and signed table frame. -/
noncomputable def steinerUnaryAugmentationsTime (size : ℕ) : ℕ :=
  let maximum := size+size*size
  size+1+(size*augmentLoopStepTime maximum+(3*maximum+6))

/-- The native loop reaches the exact bounded source result, including
the count prefix and final signed flow words. -/
noncomputable def steinerUnaryAugmentationsMachine_run {n : ℕ} (fuel : ℕ) (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) :
    let input := encodeSteinerUnaryAugmentations fuel rows source target
    TM2OutputsInTime steinerUnaryAugmentationsMachine input (some (steinerUnaryAugmentationsAnswer fuel rows source target))
      (steinerUnaryAugmentationsTime input.length) := by
  let input := encodeSteinerUnaryAugmentations fuel rows source target
  let X := input.length
  let B := X+X*X
  let keys := augmentLoopKeys source target
  let flow := encodeSteinerUnaryResidualGraph rows
  have size : X = fuel+1+keys.length+flow.length := by
    change (encodeSteinerUnaryAugmentations fuel rows source target).length = _
    rw [encodeSteinerUnaryAugmentations,augmentLoopDemand]
    simp only [keys,flow,List.length_append,augmentLoopKeyLength]
    omega
  have fuelFits : fuel ≤ X := by omega
  have keysFit : keys.length ≤ X := by omega
  have flowFits : flow.length ≤ X := by omega
  have rowsFit : rows.length ≤ X := (encodeSteinerUnaryResidualGraph_rows_le rows).trans flowFits
  have growth := Nat.mul_le_mul fuelFits rowsFit
  have bound : flow.length+fuel*rows.length ≤ B := by
    change flow.length+fuel*rows.length ≤ X+X*X
    omega
  have room : X ≤ B := Nat.le_add_right _ _
  have prepare := augmentLoopPrepare fuel rows source target
  have repeatSteps := augmentLoopBounded source target B fuel 0 rows (fuelFits.trans room) (keysFit.trans room) bound
  simp only [Nat.zero_add,Nat.add_zero] at repeatSteps
  have all := augmentLoopThen prepare repeatSteps
  change TM2OutputsInTime steinerUnaryAugmentationsMachine input
    (some (steinerUnaryAugmentationsAnswer fuel rows source target)) (steinerUnaryAugmentationsTime X)
  apply augmentLoopWithin all
  have clocks := Nat.mul_le_mul_right (augmentLoopStepTime B) fuelFits
  change X+1+(fuel*augmentLoopStepTime B+(3*B+6)) ≤ X+1+(X*augmentLoopStepTime B+(3*B+6))
  omega

/-- One uniform transition polynomial for all initial signed tables,
demands and supplied unary augmentation budgets. -/
noncomputable def steinerUnaryAugmentationsMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, ℕ × List (BinaryCapacityFlowRow (Fin n × Fin n)) × Fin n × Fin n =>
        encodeSteinerUnaryAugmentations input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2)
      id (fun input => steinerUnaryAugmentationsAnswer input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2) where
  tm := steinerUnaryAugmentationsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let maximum := (Polynomial.X : Polynomial ℕ)+Polynomial.X*Polynomial.X
    Polynomial.X+Polynomial.C 1+(Polynomial.X*(steinerUnaryAugmentOnceMachine_polytime.time.comp (Polynomial.C 2*maximum)+
      Polynomial.C 4*maximum+Polynomial.C 7)+(Polynomial.C 3*maximum+Polynomial.C 6))
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryAugmentationsTime,augmentLoopStepTime] using
      steinerUnaryAugmentationsMachine_run input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2

end OnlineReachabilityPreservers
