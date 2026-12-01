import OnlineReachabilityPreservers.SteinerUnaryCutRowsMachine
import OnlineReachabilityPreservers.SteinerUnaryIntervalArcMachine

/-! Visit the original arc occurrences and keep exactly those in the demand interval. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev IntervalRowsSymbol := SteinerGraphSeedStartSymbol
private def intervalRowsMark : IntervalRowsSymbol := Sum.inl ()
private def intervalRowsTally : IntervalRowsSymbol := steinerGraphSeedWordSymbol (some true)
private def intervalRowsEnd : IntervalRowsSymbol := steinerGraphSeedWordSymbol none
private def intervalRowsYes : IntervalRowsSymbol := steinerGraphSeedWordSymbol (some true)
private abbrev intervalRowsTallies (n : ℕ) : List IntervalRowsSymbol := List.replicate n intervalRowsTally
private def intervalRowsKey (n : ℕ) : List IntervalRowsSymbol := intervalRowsTallies n++[intervalRowsEnd]

private def intervalRowsGraph {n : ℕ} (rows : List (Fin n × Fin n)) : List IntervalRowsSymbol :=
  (encodeSteinerUnaryGraphHopCodes rows).map (Sum.inr ∘ Sum.inr)

/-- Store the demand keys, the original arc stream, and one graph-search frame. -/
def encodeSteinerUnaryIntervalRows {n : ℕ} (rows : List (Fin n × Fin n)) (demand : Fin n × Fin n) : List IntervalRowsSymbol :=
  intervalRowsKey demand.1.val++(intervalRowsKey demand.2.val++
    (encodeSteinerUnaryCutRowStream rows++intervalRowsMark::intervalRowsGraph rows))

/-- The output is the original ordered interval restriction in the separator's arc encoding. -/
def steinerUnaryIntervalRowsAnswer {n : ℕ} (rows : List (Fin n × Fin n)) (demand : Fin n × Fin n) : List IntervalRowsSymbol :=
  encodeSteinerUnaryCutRowStream (steinerIntervalArcRows rows demand)

private theorem intervalRowsKeysShape (source target : ℕ) :
    (encodeSteinerUnaryRoundPriorVector [target,source]).map (Sum.inr ∘ Sum.inr) =
      intervalRowsKey target++intervalRowsKey source := by
  simp only [encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
    List.map_replicate,List.map_singleton,intervalRowsKey,intervalRowsTallies,intervalRowsTally,intervalRowsEnd]
  rfl

private theorem intervalRowsCallShape {n : ℕ} (rows : List (Fin n × Fin n)) (demand edge : Fin n × Fin n) :
    encodeSteinerUnaryIntervalArc rows demand edge = intervalRowsKey edge.1.val++(intervalRowsKey demand.1.val++
      intervalRowsMark::(intervalRowsKey demand.2.val++(intervalRowsKey edge.2.val++intervalRowsMark::intervalRowsGraph rows))) := by
  change (encodeSteinerUnaryRoundPriorVector [edge.1.val,demand.1.val]).map (Sum.inr ∘ Sum.inr)++intervalRowsMark::
    ((encodeSteinerUnaryRoundPriorVector [demand.2.val,edge.2.val]).map (Sum.inr ∘ Sum.inr)++intervalRowsMark::intervalRowsGraph rows) = _
  rw [intervalRowsKeysShape,intervalRowsKeysShape]
  simp only [List.append_assoc]

private theorem intervalRowsArcCons {n : ℕ} (arc : Fin n × Fin n) (rows : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (arc::rows) = encodeSteinerUnaryCutRowStream [arc]++encodeSteinerUnaryCutRowStream rows := by
  unfold encodeSteinerUnaryCutRowStream
  change (encodeSteinerUnaryArcRows ([steinerUnaryArcValues arc]++rows.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_append,List.map_append]
  rfl

private theorem intervalRowsArcOne {n : ℕ} (arc : Fin n × Fin n) : encodeSteinerUnaryCutRowStream [arc] =
    intervalRowsKey arc.1.val++intervalRowsKey arc.2.val := by
  change (encodeSteinerUnaryArcRows [(arc.1.val,arc.2.val)]).map steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_cons]
  simp only [encodeSteinerUnaryArcRows,List.flatMap_nil,List.map_append,List.map_cons,List.map_replicate,
    intervalRowsTally,intervalRowsTallies,intervalRowsEnd,intervalRowsKey,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private theorem intervalRowsNoMark {n : ℕ} (rows : List (Fin n × Fin n)) : ∀ s ∈ encodeSteinerUnaryCutRowStream rows,
    s ≠ intervalRowsMark := by
  intro s member
  obtain ⟨digit,_,rfl⟩ := List.mem_map.mp member
  intro same
  cases same

private theorem intervalRowsCount {n : ℕ} (rows : List (Fin n × Fin n)) : rows.length ≤ (encodeSteinerUnaryCutRowStream rows).length := by
  induction rows with
  | nil => simp
  | cons arc rows ih =>
    rw [intervalRowsArcCons,intervalRowsArcOne]
    simp only [intervalRowsKey,List.length_cons,List.length_append]
    omega

private theorem intervalRowsFilterLength {n : ℕ} (rows : List (Fin n × Fin n)) (keep : (Fin n × Fin n) → Bool) :
    (encodeSteinerUnaryCutRowStream (rows.filter keep)).length ≤ (encodeSteinerUnaryCutRowStream rows).length := by
  induction rows with
  | nil => rfl
  | cons arc rows ih =>
    rw [intervalRowsArcCons arc rows,List.filter_cons]
    split
    · rw [intervalRowsArcCons arc (rows.filter keep),List.length_append,List.length_append]
      exact Nat.add_le_add_left ih _
    · rw [List.length_append]
      omega

/-- The filtered frame never exceeds the source arc stream in length. -/
theorem steinerUnaryIntervalRowsAnswer_length_le {n : ℕ} (rows : List (Fin n × Fin n)) (demand : Fin n × Fin n) :
    (steinerUnaryIntervalRowsAnswer rows demand).length ≤ (encodeSteinerUnaryCutRowStream rows).length :=
  intervalRowsFilterLength rows (steinerIntervalArcDecision rows demand)

private abbrev IntervalRowsChild := steinerUnaryIntervalArcMachine
private instance : Fintype IntervalRowsChild.Λ := IntervalRowsChild.ΛFin
private instance : Fintype IntervalRowsChild.σ := IntervalRowsChild.σFin

private inductive IntervalRowsField where
  | source | target | original | rowTail | rowHead
  deriving DecidableEq

private instance : Fintype IntervalRowsField where
  elems := {.source,.target,.original,.rowTail,.rowHead}
  complete := by intro field; cases field <;> simp

private inductive IntervalRowsMove where
  | parkGraph | feedPending | copyGraph | restoreGraph | feedHead | copyTarget | restoreTarget
  | copySource | restoreSource | feedTail | parkKept | appendKept | dropRejected
  | dropGraph | dropSource | dropTarget | finish
  deriving DecidableEq

private instance : Fintype IntervalRowsMove where
  elems := {.parkGraph,.feedPending,.copyGraph,.restoreGraph,.feedHead,.copyTarget,.restoreTarget,
    .copySource,.restoreSource,.feedTail,.parkKept,.appendKept,.dropRejected,.dropGraph,.dropSource,.dropTarget,.finish}
  complete := by intro part; cases part <;> simp

private inductive IntervalRowsLabel where
  | field (field : IntervalRowsField) | move (part : IntervalRowsMove) | delimiter (beforeSource : Bool) | inspect
  | child (label : IntervalRowsChild.Λ)
  deriving Fintype

private inductive IntervalRowsPort where
  | input | flag | source | target | pending | graph | copy | tail | head | candidate | output | answer
  deriving DecidableEq

private def intervalRowsSlot : IntervalRowsPort → Fin 46
  | .input => 5
  | .flag => 0
  | .source => 36
  | .target => 37
  | .pending => 38
  | .graph => 39
  | .copy => 40
  | .tail => 41
  | .head => 42
  | .candidate => 43
  | .output => 44
  | .answer => 45

private abbrev IntervalRowsRegister := Option IntervalRowsSymbol × IntervalRowsChild.σ
private abbrev IntervalRowsCode := StackMachineTag.Program (Fin 46) IntervalRowsSymbol IntervalRowsLabel IntervalRowsRegister

private def intervalRowsInitial : IntervalRowsRegister := (none,IntervalRowsChild.initialState)
private def intervalRowsNext (label : IntervalRowsLabel) : IntervalRowsCode := load (fun _ => intervalRowsInitial) (goto fun _ => label)
private def intervalRowsStop : IntervalRowsCode := load (fun _ => intervalRowsInitial) halt
private def intervalRowsPop (port : IntervalRowsPort) (rest : IntervalRowsCode) : IntervalRowsCode :=
  pop (intervalRowsSlot port) (fun _ word => (word,IntervalRowsChild.initialState)) rest
private def intervalRowsKeep (ports : List IntervalRowsPort) (rest : IntervalRowsCode) : IntervalRowsCode :=
  ports.foldr (fun port code => push (intervalRowsSlot port) (fun r => r.1.getD intervalRowsMark) code) rest

private def intervalRowsFieldSource : IntervalRowsField → IntervalRowsPort
  | .rowTail | .rowHead => .pending
  | _ => .input

private def intervalRowsFieldMore : IntervalRowsField → List IntervalRowsPort
  | .source => [.source]
  | .target => [.target]
  | .original => [.candidate]
  | .rowTail => [.tail,.candidate]
  | .rowHead => [.head,.candidate]

private def intervalRowsFieldEnd : IntervalRowsField → List IntervalRowsPort
  | .original => []
  | field => intervalRowsFieldMore field

private def intervalRowsFieldToken : IntervalRowsField → IntervalRowsSymbol
  | .original => intervalRowsMark
  | _ => intervalRowsEnd

private def intervalRowsFieldAfter : IntervalRowsField → IntervalRowsLabel
  | .source => .field .target
  | .target => .field .original
  | .original => .move .parkGraph
  | .rowTail => .field .rowHead
  | .rowHead => .move .copyGraph

private def intervalRowsSource : IntervalRowsMove → IntervalRowsPort
  | .parkGraph => .input
  | .feedPending | .parkKept | .dropRejected => .candidate
  | .copyGraph | .dropGraph => .graph
  | .restoreGraph | .restoreSource | .restoreTarget | .appendKept => .copy
  | .feedHead => .head
  | .feedTail => .tail
  | .copyTarget | .dropTarget => .target
  | .copySource | .dropSource => .source
  | .finish => .output

private def intervalRowsDestination : IntervalRowsMove → List IntervalRowsPort
  | .parkGraph | .restoreGraph => [.graph]
  | .feedPending => [.pending]
  | .copyGraph | .copySource | .copyTarget => [.input,.copy]
  | .feedHead | .feedTail => [.input]
  | .restoreSource => [.source]
  | .restoreTarget => [.target]
  | .parkKept => [.copy]
  | .appendKept => [.output]
  | .finish => [.answer]
  | .dropRejected | .dropGraph | .dropSource | .dropTarget => []

private def intervalRowsChildStart : IntervalRowsLabel := .child IntervalRowsChild.main

private def intervalRowsAfter : IntervalRowsMove → Option IntervalRowsLabel
  | .parkGraph => some (.move .feedPending)
  | .feedPending | .appendKept | .dropRejected => some (.field .rowTail)
  | .copyGraph => some (.move .restoreGraph)
  | .restoreGraph => some (.delimiter false)
  | .feedHead => some (.move .copyTarget)
  | .copyTarget => some (.move .restoreTarget)
  | .restoreTarget => some (.delimiter true)
  | .copySource => some (.move .restoreSource)
  | .restoreSource => some (.move .feedTail)
  | .feedTail => some intervalRowsChildStart
  | .parkKept => some (.move .appendKept)
  | .dropGraph => some (.move .dropSource)
  | .dropSource => some (.move .dropTarget)
  | .dropTarget => some (.move .finish)
  | .finish => none

private def intervalRowsChildTag :
    StackMachineTag IntervalRowsSymbol IntervalRowsSymbol IntervalRowsChild.Λ IntervalRowsLabel IntervalRowsChild.σ IntervalRowsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def intervalRowsChildSlots : Fin 36 ↪ Fin 46 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 46 → ℕ) same)

private def intervalRowsChildCode : IntervalRowsLabel →
    StackMachineTag.Program (Fin 36) IntervalRowsSymbol IntervalRowsLabel IntervalRowsRegister
  | .child label => intervalRowsChildTag.returningStatement .inspect (IntervalRowsChild.m label)
  | _ => halt

private def intervalRowsProgram : IntervalRowsLabel → IntervalRowsCode
  | .field field => intervalRowsPop (intervalRowsFieldSource field) <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some (intervalRowsFieldToken field)))
          (intervalRowsKeep (intervalRowsFieldEnd field) (intervalRowsNext (intervalRowsFieldAfter field)))
          (intervalRowsKeep (intervalRowsFieldMore field) (intervalRowsNext (.field field))))
        (intervalRowsNext (.move .dropGraph))
  | .move part => intervalRowsPop (intervalRowsSource part) <|
      branch (fun r => r.1.isSome)
        (intervalRowsKeep (intervalRowsDestination part) (intervalRowsNext (.move part)))
        ((intervalRowsAfter part).elim intervalRowsStop intervalRowsNext)
  | .delimiter beforeSource => push (intervalRowsSlot .input) (fun _ => intervalRowsMark)
      (intervalRowsNext (.move (if beforeSource then .copySource else .feedHead)))
  | .inspect => intervalRowsPop .flag <|
      branch (fun r => decide (r.1 = some intervalRowsYes))
        (intervalRowsNext (.move .parkKept)) (intervalRowsNext (.move .dropRejected))
  | .child label => StackIndexEmbedding.statement intervalRowsChildSlots (intervalRowsChildCode (.child label))

/-- Scan every original arc in order with the shared native interval test. -/
abbrev steinerUnaryIntervalRowsMachine : FinTM2 where
  K := Fin 46
  k₀ := 5
  k₁ := 45
  Γ _ := IntervalRowsSymbol
  Λ := IntervalRowsLabel
  main := .field .source
  σ := IntervalRowsRegister
  initialState := intervalRowsInitial
  m := intervalRowsProgram

@[ext]
private structure IntervalRowsWords where
  input : List IntervalRowsSymbol := []
  flag : List IntervalRowsSymbol := []
  source : List IntervalRowsSymbol := []
  target : List IntervalRowsSymbol := []
  pending : List IntervalRowsSymbol := []
  graph : List IntervalRowsSymbol := []
  copy : List IntervalRowsSymbol := []
  tail : List IntervalRowsSymbol := []
  head : List IntervalRowsSymbol := []
  candidate : List IntervalRowsSymbol := []
  output : List IntervalRowsSymbol := []
  answer : List IntervalRowsSymbol := []

private def intervalRowsGet (words : IntervalRowsWords) : IntervalRowsPort → List IntervalRowsSymbol
  | .input => words.input
  | .flag => words.flag
  | .source => words.source
  | .target => words.target
  | .pending => words.pending
  | .graph => words.graph
  | .copy => words.copy
  | .tail => words.tail
  | .head => words.head
  | .candidate => words.candidate
  | .output => words.output
  | .answer => words.answer

private def intervalRowsPut (words : IntervalRowsWords) (port : IntervalRowsPort) (word : List IntervalRowsSymbol) : IntervalRowsWords :=
  match port with
  | .input => {words with input := word}
  | .flag => {words with flag := word}
  | .source => {words with source := word}
  | .target => {words with target := word}
  | .pending => {words with pending := word}
  | .graph => {words with graph := word}
  | .copy => {words with copy := word}
  | .tail => {words with tail := word}
  | .head => {words with head := word}
  | .candidate => {words with candidate := word}
  | .output => {words with output := word}
  | .answer => {words with answer := word}

private def intervalRowsTapes (words : IntervalRowsWords) (i : Fin 46) : List IntervalRowsSymbol :=
  if i = 5 then words.input else if i = 0 then words.flag else if i = 36 then words.source
  else if i = 37 then words.target else if i = 38 then words.pending else if i = 39 then words.graph
  else if i = 40 then words.copy else if i = 41 then words.tail else if i = 42 then words.head
  else if i = 43 then words.candidate else if i = 44 then words.output else if i = 45 then words.answer else []

private def intervalRowsCfg (label : Option IntervalRowsLabel) (words : IntervalRowsWords) : steinerUnaryIntervalRowsMachine.Cfg :=
  ⟨label,intervalRowsInitial,intervalRowsTapes words⟩

private abbrev IntervalRowsRun (a b : steinerUnaryIntervalRowsMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryIntervalRowsMachine.step a (some b) time

private def intervalRowsOne {a b : steinerUnaryIntervalRowsMachine.Cfg}
    (step : steinerUnaryIntervalRowsMachine.step a = some b) : IntervalRowsRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def intervalRowsThen {a b c : steinerUnaryIntervalRowsMachine.Cfg} {x y : ℕ}
    (first : IntervalRowsRun a b x) (second : IntervalRowsRun b c y) : IntervalRowsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def intervalRowsWithin {a b : steinerUnaryIntervalRowsMachine.Cfg} {x y : ℕ}
    (run : IntervalRowsRun a b x) (fits : x ≤ y) : IntervalRowsRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem intervalRowsTapeRead (words : IntervalRowsWords) (port : IntervalRowsPort) :
    intervalRowsTapes words (intervalRowsSlot port) = intervalRowsGet words port := by
  cases port <;> rfl

private theorem intervalRowsTapeWrite (words : IntervalRowsWords) (port : IntervalRowsPort) (data : List IntervalRowsSymbol) :
    Function.update (intervalRowsTapes words) (intervalRowsSlot port) data =
      intervalRowsTapes (intervalRowsPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem intervalRowsGetPut (words : IntervalRowsWords) (port read : IntervalRowsPort) (data : List IntervalRowsSymbol) :
    intervalRowsGet (intervalRowsPut words port data) read = if read = port then data else intervalRowsGet words read := by
  cases port <;> cases read <;> rfl

private theorem intervalRowsPutPut (words : IntervalRowsWords) (port : IntervalRowsPort)
    (first second : List IntervalRowsSymbol) :
    intervalRowsPut (intervalRowsPut words port first) port second = intervalRowsPut words port second := by
  cases port <;> rfl

private theorem intervalRowsWordsEq {a b : IntervalRowsWords} (equal : ∀ port, intervalRowsGet a port = intervalRowsGet b port) :
    a = b :=
  IntervalRowsWords.ext (equal .input) (equal .flag) (equal .source) (equal .target) (equal .pending) (equal .graph)
    (equal .copy) (equal .tail) (equal .head) (equal .candidate) (equal .output) (equal .answer)

private def intervalRowsPrepend (ports : List IntervalRowsPort) (data : List IntervalRowsSymbol)
    (words : IntervalRowsWords) : IntervalRowsWords :=
  ports.foldl (fun ws port => intervalRowsPut ws port (data++intervalRowsGet ws port)) words

private theorem intervalRowsPrependRead (ports : List IntervalRowsPort) (unique : ports.Nodup)
    (data : List IntervalRowsSymbol) (words : IntervalRowsWords) (port : IntervalRowsPort) :
    intervalRowsGet (intervalRowsPrepend ports data words) port =
      if port ∈ ports then data++intervalRowsGet words port else intervalRowsGet words port := by
  induction ports generalizing words with
  | nil => simp [intervalRowsPrepend]
  | cons first rest ih =>
    let next := intervalRowsPut words first (data++intervalRowsGet words first)
    have separate := List.nodup_cons.mp unique
    change intervalRowsGet (intervalRowsPrepend rest data next) port =
      if port ∈ first::rest then data++intervalRowsGet words port else intervalRowsGet words port
    rw [ih separate.2,intervalRowsGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem intervalRowsPrependEmpty (ports : List IntervalRowsPort) (unique : ports.Nodup) (words : IntervalRowsWords) :
    intervalRowsPrepend ports [] words = words := by
  apply intervalRowsWordsEq
  intro port
  simp only [intervalRowsPrependRead ports unique,List.nil_append,ite_self]

private theorem intervalRowsPrependAppend (ports : List IntervalRowsPort) (unique : ports.Nodup)
    (first second : List IntervalRowsSymbol) (words : IntervalRowsWords) :
    intervalRowsPrepend ports first (intervalRowsPrepend ports second words) = intervalRowsPrepend ports (first++second) words := by
  apply intervalRowsWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [intervalRowsPrependRead ports unique,present,List.append_assoc]

private theorem intervalRowsPrependWrite (ports : List IntervalRowsPort) (unique : ports.Nodup)
    (part : IntervalRowsPort) (apart : part ∉ ports) (prefixWord data : List IntervalRowsSymbol) (words : IntervalRowsWords) :
    intervalRowsPrepend ports prefixWord (intervalRowsPut words part data) =
      intervalRowsPut (intervalRowsPrepend ports prefixWord words) part data := by
  apply intervalRowsWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [intervalRowsPrependRead ports unique,intervalRowsGetPut,apart]
  · simp [intervalRowsPrependRead ports unique,intervalRowsGetPut,same]

private theorem intervalRowsKeepStepAux (ports : List IntervalRowsPort) (symbol : IntervalRowsSymbol)
    (rest : IntervalRowsCode) (words : IntervalRowsWords) :
    TM2.stepAux (intervalRowsKeep ports rest)
        (some symbol,IntervalRowsChild.initialState)
        (intervalRowsTapes words) =
      TM2.stepAux rest
        (some symbol,IntervalRowsChild.initialState)
        (intervalRowsTapes (intervalRowsPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (intervalRowsKeep ports rest) _ (Function.update (intervalRowsTapes words) (intervalRowsSlot port)
        (symbol::intervalRowsTapes words (intervalRowsSlot port))) = _
    rw [intervalRowsTapeRead,intervalRowsTapeWrite]
    exact ih _

private theorem intervalRowsMoveUnique (part : IntervalRowsMove) : (intervalRowsDestination part).Nodup := by
  cases part <;> decide +revert

private theorem intervalRowsMoveApart (part : IntervalRowsMove) : intervalRowsSource part ∉ intervalRowsDestination part := by
  cases part <;> decide +revert

private theorem intervalRowsMoveOne (part : IntervalRowsMove) (symbol : IntervalRowsSymbol) (tail : List IntervalRowsSymbol)
    (words : IntervalRowsWords) :
    steinerUnaryIntervalRowsMachine.step
      (intervalRowsCfg (some (.move part)) (intervalRowsPut words (intervalRowsSource part) (symbol::tail))) =
      some (intervalRowsCfg (some (.move part))
        (intervalRowsPut (intervalRowsPrepend (intervalRowsDestination part) [symbol] words) (intervalRowsSource part) tail)) := by
  change some (TM2.stepAux (intervalRowsProgram (.move part)) intervalRowsInitial
    (intervalRowsTapes (intervalRowsPut words (intervalRowsSource part) (symbol::tail)))) = _
  simp only [intervalRowsProgram,intervalRowsPop,TM2.stepAux,intervalRowsTapeRead,intervalRowsGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,intervalRowsTapeWrite,intervalRowsPutPut]
  rw [intervalRowsKeepStepAux,intervalRowsPrependWrite _ (intervalRowsMoveUnique part) _ (intervalRowsMoveApart part)]
  rfl

private theorem intervalRowsMoveLast (part : IntervalRowsMove) (words : IntervalRowsWords) :
    steinerUnaryIntervalRowsMachine.step
      (intervalRowsCfg (some (.move part)) (intervalRowsPut words (intervalRowsSource part) [])) =
      some (intervalRowsCfg (intervalRowsAfter part) (intervalRowsPut words (intervalRowsSource part) [])) := by
  change some (TM2.stepAux (intervalRowsProgram (.move part)) intervalRowsInitial
    (intervalRowsTapes (intervalRowsPut words (intervalRowsSource part) []))) = _
  simp only [intervalRowsProgram,intervalRowsPop,TM2.stepAux,intervalRowsTapeRead,intervalRowsGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,intervalRowsTapeWrite,intervalRowsPutPut]
  cases intervalRowsAfter part <;> rfl

private def intervalRowsMove (part : IntervalRowsMove) (word : List IntervalRowsSymbol) (words : IntervalRowsWords) :
    IntervalRowsRun (intervalRowsCfg (some (.move part)) (intervalRowsPut words (intervalRowsSource part) word))
      (intervalRowsCfg (intervalRowsAfter part) (intervalRowsPut
        (intervalRowsPrepend (intervalRowsDestination part) word.reverse words) (intervalRowsSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,intervalRowsPrependEmpty _ (intervalRowsMoveUnique part)]
    exact intervalRowsOne (intervalRowsMoveLast part words)
  | cons symbol word ih =>
    have first := intervalRowsOne (intervalRowsMoveOne part symbol word words)
    have all := intervalRowsThen first (ih (intervalRowsPrepend (intervalRowsDestination part) [symbol] words))
    rw [intervalRowsPrependAppend _ (intervalRowsMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem intervalRowsMoreUnique (field : IntervalRowsField) : (intervalRowsFieldMore field).Nodup := by
  cases field <;> decide

private theorem intervalRowsEndUnique (field : IntervalRowsField) : (intervalRowsFieldEnd field).Nodup := by
  cases field <;> decide

private theorem intervalRowsMoreApart (field : IntervalRowsField) : intervalRowsFieldSource field ∉ intervalRowsFieldMore field := by
  cases field <;> decide

private theorem intervalRowsEndApart (field : IntervalRowsField) : intervalRowsFieldSource field ∉ intervalRowsFieldEnd field := by
  cases field <;> decide

private theorem intervalRowsReadOne (field : IntervalRowsField) (symbol : IntervalRowsSymbol) (remaining : List IntervalRowsSymbol)
    (words : IntervalRowsWords) (different : symbol ≠ intervalRowsFieldToken field) :
    steinerUnaryIntervalRowsMachine.step
      (intervalRowsCfg (some (.field field)) (intervalRowsPut words (intervalRowsFieldSource field) (symbol::remaining))) =
      some (intervalRowsCfg (some (.field field))
        (intervalRowsPut (intervalRowsPrepend (intervalRowsFieldMore field) [symbol] words) (intervalRowsFieldSource field) remaining)) := by
  change some (TM2.stepAux (intervalRowsProgram (.field field)) intervalRowsInitial (intervalRowsTapes
    (intervalRowsPut words (intervalRowsFieldSource field) (symbol::remaining)))) = _
  simp only [intervalRowsProgram,intervalRowsPop,TM2.stepAux,intervalRowsTapeRead,intervalRowsGetPut,ite_true,intervalRowsTapeWrite,
    intervalRowsPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
    Option.some.injEq,different,decide_false,Bool.cond_false]
  rw [intervalRowsKeepStepAux,intervalRowsPrependWrite _ (intervalRowsMoreUnique field) _ (intervalRowsMoreApart field)]
  rfl

private theorem intervalRowsReadLast (field : IntervalRowsField) (remaining : List IntervalRowsSymbol) (words : IntervalRowsWords) :
    steinerUnaryIntervalRowsMachine.step (intervalRowsCfg (some (.field field))
      (intervalRowsPut words (intervalRowsFieldSource field) (intervalRowsFieldToken field::remaining))) =
      some (intervalRowsCfg (some (intervalRowsFieldAfter field))
        (intervalRowsPut (intervalRowsPrepend (intervalRowsFieldEnd field) [intervalRowsFieldToken field] words)
          (intervalRowsFieldSource field) remaining)) := by
  change some (TM2.stepAux (intervalRowsProgram (.field field)) intervalRowsInitial (intervalRowsTapes
    (intervalRowsPut words (intervalRowsFieldSource field) (intervalRowsFieldToken field::remaining)))) = _
  simp only [intervalRowsProgram,intervalRowsPop,TM2.stepAux,intervalRowsTapeRead,intervalRowsGetPut,ite_true,intervalRowsTapeWrite,
    intervalRowsPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,decide_true,Bool.cond_true]
  rw [intervalRowsKeepStepAux,intervalRowsPrependWrite _ (intervalRowsEndUnique field) _ (intervalRowsEndApart field)]
  rfl

private def intervalRowsScan (field : IntervalRowsField) (data remaining : List IntervalRowsSymbol) (words : IntervalRowsWords)
    (noEnd : ∀ s ∈ data, s ≠ intervalRowsFieldToken field) :
    IntervalRowsRun (intervalRowsCfg (some (.field field))
        (intervalRowsPut words (intervalRowsFieldSource field) (data++intervalRowsFieldToken field::remaining)))
      (intervalRowsCfg (some (intervalRowsFieldAfter field)) (intervalRowsPut
        (intervalRowsPrepend (intervalRowsFieldEnd field) [intervalRowsFieldToken field]
          (intervalRowsPrepend (intervalRowsFieldMore field) data.reverse words)) (intervalRowsFieldSource field) remaining))
      (data.length+1) := by
  induction data generalizing words with
  | nil =>
    rw [List.reverse_nil,intervalRowsPrependEmpty _ (intervalRowsMoreUnique field)]
    exact intervalRowsOne (intervalRowsReadLast field remaining words)
  | cons symbol data ih =>
    have one := intervalRowsOne (intervalRowsReadOne field symbol (data++intervalRowsFieldToken field::remaining) words
      (noEnd symbol List.mem_cons_self))
    have tail := ih (intervalRowsPrepend (intervalRowsFieldMore field) [symbol] words)
      (fun other present => noEnd other (List.mem_cons_of_mem _ present))
    have all := intervalRowsThen one tail
    rw [intervalRowsPrependAppend _ (intervalRowsMoreUnique field)] at all
    simpa only [List.reverse_cons,List.length_cons,List.cons_append,Nat.add_comm] using all

private theorem intervalRowsInit (word : List IntervalRowsSymbol) :
    initList steinerUnaryIntervalRowsMachine word = intervalRowsCfg (some (.field .source)) {input := word} := by
  apply congrArg (fun stk : Fin 46 → List IntervalRowsSymbol =>
    (⟨some (.field .source),intervalRowsInitial,stk⟩ : steinerUnaryIntervalRowsMachine.Cfg))
  funext i
  simp [steinerUnaryIntervalRowsMachine,intervalRowsTapes]

private theorem intervalRowsHalt (word : List IntervalRowsSymbol) :
    haltList steinerUnaryIntervalRowsMachine word = intervalRowsCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 46 → List IntervalRowsSymbol =>
    (⟨none,intervalRowsInitial,stk⟩ : steinerUnaryIntervalRowsMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem intervalRowsNoDivider (n : ℕ) (symbol : IntervalRowsSymbol) (member : symbol ∈ intervalRowsTallies n) :
    symbol ≠ intervalRowsEnd := by
  have exactSymbol : symbol = intervalRowsTally := List.eq_of_mem_replicate member
  subst symbol
  decide

private def intervalRowsHeld (source target pending graph output : List IntervalRowsSymbol) : IntervalRowsWords :=
  {source := source.reverse,target := target.reverse,pending := pending,graph := graph.reverse,output := output.reverse}

private def intervalRowsReady (source target pending graph output : List IntervalRowsSymbol) : steinerUnaryIntervalRowsMachine.Cfg :=
  intervalRowsCfg (some (.field .rowTail)) (intervalRowsHeld source target pending graph output)

private theorem intervalRowsReverseKey (value : ℕ) : (intervalRowsKey value).reverse = intervalRowsEnd::(intervalRowsTallies value).reverse := by
  simp only [intervalRowsKey,List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append]

private def intervalRowsPrepare (s t : ℕ) (rows graph : List IntervalRowsSymbol)
    (noMark : ∀ symbol ∈ rows, symbol ≠ intervalRowsMark) :
    let source := intervalRowsKey s
    let target := intervalRowsKey t
    let input := source++(target++(rows++intervalRowsMark::graph))
    IntervalRowsRun (initList steinerUnaryIntervalRowsMachine input) (intervalRowsReady source target rows graph [])
      (2*input.length+2) := by
  intro source target input
  let beforeRows := rows++intervalRowsMark::graph
  have readSource := intervalRowsScan .source (intervalRowsTallies s) (target++beforeRows) {} (intervalRowsNoDivider s)
  have readTarget := intervalRowsScan .target (intervalRowsTallies t) beforeRows {source := source.reverse} (intervalRowsNoDivider t)
  have readRows := intervalRowsScan .original rows graph {source := source.reverse,target := target.reverse} noMark
  have park := intervalRowsMove .parkGraph graph {source := source.reverse,target := target.reverse,candidate := rows.reverse}
  have feed := intervalRowsMove .feedPending rows.reverse {source := source.reverse,target := target.reverse,graph := graph.reverse}
  simp only [intervalRowsFieldSource,intervalRowsFieldToken,intervalRowsFieldEnd,intervalRowsFieldMore,intervalRowsFieldAfter,
    intervalRowsPut,intervalRowsGet,intervalRowsPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,List.singleton_append]
    at readSource readTarget readRows
  simp only [intervalRowsSource,intervalRowsDestination,intervalRowsAfter,intervalRowsPut,intervalRowsGet,intervalRowsPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park feed
  rw [← intervalRowsReverseKey s] at readSource
  rw [← intervalRowsReverseKey t] at readTarget
  have targetShape : target++beforeRows = intervalRowsTallies t++intervalRowsEnd::beforeRows := by
    simp only [target,intervalRowsKey,List.append_assoc,List.singleton_append]
  rw [← targetShape] at readTarget
  have all := intervalRowsThen (intervalRowsThen (intervalRowsThen (intervalRowsThen readSource readTarget) readRows) park) feed
  have shape : input = intervalRowsTallies s++intervalRowsEnd::(target++beforeRows) := by
    simp only [input,source,intervalRowsKey,beforeRows,List.append_assoc,List.singleton_append]
  rw [intervalRowsInit,shape]
  apply intervalRowsWithin all
  simp only [beforeRows,target,intervalRowsKey,intervalRowsTallies,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

private def intervalRowsLoadCandidate (u v : ℕ) (source target pending graph output : List IntervalRowsSymbol) :
    let tailWord := intervalRowsKey u
    let headWord := intervalRowsKey v
    let key := tailWord++headWord
    IntervalRowsRun (intervalRowsReady source target (key++pending) graph output)
      (intervalRowsCfg (some (.move .copyGraph))
        {intervalRowsHeld source target pending graph output with tail := tailWord.reverse,head := headWord.reverse,candidate := key.reverse})
      key.length := by
  intro tailWord headWord key
  let held := intervalRowsHeld source target [] graph output
  have takeTail := intervalRowsScan .rowTail (intervalRowsTallies u) (headWord++pending) held (intervalRowsNoDivider u)
  have takeHead := intervalRowsScan .rowHead (intervalRowsTallies v) pending
    {held with tail := tailWord.reverse,candidate := tailWord.reverse} (intervalRowsNoDivider v)
  simp only [intervalRowsFieldSource,intervalRowsFieldToken,intervalRowsFieldEnd,intervalRowsFieldMore,intervalRowsFieldAfter,
    intervalRowsPut,intervalRowsGet,intervalRowsPrepend,List.foldl_cons,List.foldl_nil,held,intervalRowsHeld,
    List.append_nil,List.singleton_append] at takeTail takeHead
  rw [← intervalRowsReverseKey u] at takeTail
  have inputShape : key++pending = intervalRowsTallies u++intervalRowsEnd::(headWord++pending) := by
    simp only [key,tailWord,intervalRowsKey,List.append_assoc,List.cons_append,List.nil_append]
  have headShape : headWord++pending = intervalRowsTallies v++intervalRowsEnd::pending := by
    simp only [headWord,intervalRowsKey,List.append_assoc,List.singleton_append]
  rw [← headShape] at takeHead
  have all := intervalRowsThen takeTail takeHead
  have resultShape : key.reverse = intervalRowsEnd::((intervalRowsTallies v).reverse++tailWord.reverse) := by
    simp only [key,headWord,intervalRowsReverseKey,List.reverse_append,List.cons_append]
  simp only [intervalRowsReady,intervalRowsHeld,inputShape,resultShape,headWord,intervalRowsReverseKey]
  apply intervalRowsWithin all
  simp only [key,tailWord,headWord,intervalRowsKey,intervalRowsTallies,List.length_append,List.length_cons,List.length_replicate,List.length_nil]
  omega

private theorem intervalRowsDelimiter (beforeSource : Bool) (words : IntervalRowsWords) :
    steinerUnaryIntervalRowsMachine.step (intervalRowsCfg (some (.delimiter beforeSource)) words) =
      some (intervalRowsCfg (some (.move (if beforeSource then .copySource else .feedHead)))
        {words with input := intervalRowsMark::words.input}) := by
  change some (⟨some (.move (if beforeSource then .copySource else .feedHead)),intervalRowsInitial,
    Function.update (intervalRowsTapes words) (intervalRowsSlot .input) (intervalRowsMark::words.input)⟩ :
      steinerUnaryIntervalRowsMachine.Cfg) = _
  rw [intervalRowsTapeWrite]
  rfl

private def intervalRowsFeedPacket (tailWord headWord source target pending graph output : List IntervalRowsSymbol) :
    let key := tailWord++headWord
    let input := tailWord++(source++intervalRowsMark::(target++(headWord++intervalRowsMark::graph)))
    let held := intervalRowsHeld source target pending graph output
    IntervalRowsRun (intervalRowsCfg (some (.move .copyGraph))
        {held with tail := tailWord.reverse,head := headWord.reverse,candidate := key.reverse})
      (intervalRowsCfg (some intervalRowsChildStart) {held with input := input,candidate := key.reverse})
      (key.length+2*(source.length+target.length+graph.length)+10) := by
  intro key input held
  let saved := {held with candidate := key.reverse}
  let tailSaved := {saved with tail := tailWord.reverse}
  let both := {tailSaved with head := headWord.reverse}
  let throughHead := headWord++intervalRowsMark::graph
  let throughTarget := target++throughHead
  let throughSource := source++intervalRowsMark::throughTarget
  have copyGraph := intervalRowsMove .copyGraph graph.reverse both
  have restoreGraph := intervalRowsMove .restoreGraph graph {both with input := graph,graph := []}
  have markGraph := intervalRowsOne (intervalRowsDelimiter false {both with input := graph})
  have feedHead := intervalRowsMove .feedHead headWord.reverse {tailSaved with input := intervalRowsMark::graph}
  have copyTarget := intervalRowsMove .copyTarget target.reverse {tailSaved with input := throughHead}
  have restoreTarget := intervalRowsMove .restoreTarget target {tailSaved with input := throughTarget,target := []}
  have markSecond := intervalRowsOne (intervalRowsDelimiter true {tailSaved with input := throughTarget})
  have copySource := intervalRowsMove .copySource source.reverse {tailSaved with input := intervalRowsMark::throughTarget}
  have restoreSource := intervalRowsMove .restoreSource source {tailSaved with input := throughSource,source := []}
  have feedTail := intervalRowsMove .feedTail tailWord.reverse {saved with input := throughSource}
  simp only [intervalRowsSource,intervalRowsDestination,intervalRowsAfter,intervalRowsPut,intervalRowsGet,intervalRowsPrepend,
    intervalRowsHeld,held,saved,tailSaved,both,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse]
    at copyGraph restoreGraph feedHead copyTarget restoreTarget copySource restoreSource feedTail
  have all := intervalRowsThen (intervalRowsThen (intervalRowsThen (intervalRowsThen (intervalRowsThen
      (intervalRowsThen (intervalRowsThen (intervalRowsThen (intervalRowsThen copyGraph restoreGraph) markGraph) feedHead)
        copyTarget) restoreTarget) markSecond) copySource) restoreSource) feedTail
  apply intervalRowsWithin all
  simp only [key,List.length_append]
  omega

private theorem intervalRowsInspect (keep : Bool) (words : IntervalRowsWords) :
    steinerUnaryIntervalRowsMachine.step
      (intervalRowsCfg (some .inspect) {words with flag := [steinerGraphSeedWordSymbol (some keep)]}) =
      some (intervalRowsCfg (some (.move (if keep then .parkKept else .dropRejected))) {words with flag := []}) := by
  cases keep with
  | false =>
    change some (⟨some (.move .dropRejected),intervalRowsInitial,Function.update
      (intervalRowsTapes {words with flag := [steinerGraphSeedWordSymbol (some false)]}) (intervalRowsSlot .flag) []⟩ :
      steinerUnaryIntervalRowsMachine.Cfg) = _
    rw [intervalRowsTapeWrite]
    rfl
  | true =>
    change some (⟨some (.move .parkKept),intervalRowsInitial,Function.update
      (intervalRowsTapes {words with flag := [steinerGraphSeedWordSymbol (some true)]}) (intervalRowsSlot .flag) []⟩ :
      steinerUnaryIntervalRowsMachine.Cfg) = _
    rw [intervalRowsTapeWrite]
    rfl

private def intervalRowsApply (keep : Bool) (source target pending graph output key : List IntervalRowsSymbol) :
    let held := intervalRowsHeld source target pending graph output
    IntervalRowsRun (intervalRowsCfg (some .inspect)
        {held with candidate := key.reverse,flag := [steinerGraphSeedWordSymbol (some keep)]})
      (intervalRowsReady source target pending graph (if keep then output++key else output)) (2*key.length+3) := by
  intro held
  cases keep with
  | false =>
    have flag := intervalRowsOne (intervalRowsInspect false {held with candidate := key.reverse})
    have discard := intervalRowsMove .dropRejected key.reverse held
    simp only [intervalRowsSource,intervalRowsDestination,intervalRowsAfter,intervalRowsPut,intervalRowsPrepend,
      List.foldl_nil,List.length_reverse] at discard
    apply intervalRowsWithin (intervalRowsThen flag discard)
    omega
  | true =>
    have flag := intervalRowsOne (intervalRowsInspect true {held with candidate := key.reverse})
    have reverse := intervalRowsMove .parkKept key.reverse held
    have save := intervalRowsMove .appendKept key held
    simp only [intervalRowsSource,intervalRowsDestination,intervalRowsAfter,intervalRowsPut,intervalRowsGet,intervalRowsPrepend,
      intervalRowsHeld,held,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at reverse save
    simp only [intervalRowsReady,intervalRowsHeld,ite_true,List.reverse_append]
    apply intervalRowsWithin (intervalRowsThen (intervalRowsThen flag reverse) save)
    omega

private def intervalRowsDone (source target graph output : List IntervalRowsSymbol) :
    IntervalRowsRun (intervalRowsReady source target [] graph output) (haltList steinerUnaryIntervalRowsMachine output)
      (source.length+target.length+graph.length+output.length+5) := by
  let held := intervalRowsHeld source target [] graph output
  have empty : IntervalRowsRun (intervalRowsReady source target [] graph output)
      (intervalRowsCfg (some (.move .dropGraph)) held) 1 := by
    apply intervalRowsOne
    change some (⟨some (.move .dropGraph),intervalRowsInitial,Function.update
      (intervalRowsTapes held) (intervalRowsSlot .pending) []⟩ : steinerUnaryIntervalRowsMachine.Cfg) = _
    rw [intervalRowsTapeWrite]
    rfl
  have discardGraph := intervalRowsMove .dropGraph graph.reverse {source := source.reverse,target := target.reverse,output := output.reverse}
  have discardSource := intervalRowsMove .dropSource source.reverse {target := target.reverse,output := output.reverse}
  have discardTarget := intervalRowsMove .dropTarget target.reverse {output := output.reverse}
  have finish := intervalRowsMove .finish output.reverse {}
  simp only [intervalRowsSource,intervalRowsDestination,intervalRowsAfter,intervalRowsPut,intervalRowsGet,intervalRowsPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at discardGraph discardSource discardTarget finish
  rw [intervalRowsHalt]
  apply intervalRowsWithin
    (intervalRowsThen (intervalRowsThen (intervalRowsThen (intervalRowsThen empty discardGraph) discardSource) discardTarget) finish)
  omega

private noncomputable def intervalRowsMounted (held : IntervalRowsWords) (c : IntervalRowsChild.Cfg) :
    steinerUnaryIntervalRowsMachine.Cfg :=
  StackIndexEmbedding.configuration intervalRowsChildSlots (intervalRowsTapes held)
    (intervalRowsChildTag.returningConfiguration .inspect c)

private theorem intervalRowsHeldBelow (held : IntervalRowsWords) (live : held.input = []) (flag : held.flag = [])
    (i : Fin 46) (below : i.val < 36) : intervalRowsTapes held i = [] := by
  have apart (j : Fin 46) (above : 36 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [intervalRowsTapes,live,flag,apart 36 (by decide),apart 37 (by decide),apart 38 (by decide),apart 39 (by decide),
    apart 40 (by decide),apart 41 (by decide),apart 42 (by decide),apart 43 (by decide),apart 44 (by decide),apart 45 (by decide)]

private theorem intervalRowsBoundary (held : IntervalRowsWords) (live : held.input = []) (flag : held.flag = [])
    (port : Fin 36) (hostPort : IntervalRowsPort) (portEq : intervalRowsChildSlots port = intervalRowsSlot hostPort)
    (word : List IntervalRowsSymbol) (label : IntervalRowsLabel) (c : IntervalRowsChild.Cfg)
    (atLabel : (intervalRowsChildTag.returningConfiguration .inspect c).l = some label)
    (atRegister : c.var = IntervalRowsChild.initialState) (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    intervalRowsMounted held c = intervalRowsCfg (some label) (intervalRowsPut held hostPort word) := by
  have tapes : StackIndexEmbedding.tapesAt intervalRowsChildSlots c.stk (intervalRowsTapes held) =
      Function.update (intervalRowsTapes held) (intervalRowsChildSlots port) word := by
    funext i
    by_cases used : ∃ j, intervalRowsChildSlots j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · have below : (intervalRowsChildSlots j).val < 36 := j.isLt
        rw [ite_eq_right same,Function.update_of_ne (intervalRowsChildSlots.injective.ne same),intervalRowsHeldBelow held live flag _ below]
    · have outside : ∀ j, intervalRowsChildSlots j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(intervalRowsChildTag.returningConfiguration .inspect c).l,(none,c.var),
    StackIndexEmbedding.tapesAt intervalRowsChildSlots (fun i => (c.stk i).map id) (intervalRowsTapes held)⟩ :
    steinerUnaryIntervalRowsMachine.Cfg) = _
  simp only [List.map_id]
  rw [atLabel,atRegister,tapes,portEq,intervalRowsTapeWrite]
  rfl

private noncomputable def intervalRowsRunChild (held : IntervalRowsWords) (live : held.input = []) (flag : held.flag = [])
    {input output : List IntervalRowsSymbol} {time : ℕ} (run : TM2OutputsInTime IntervalRowsChild input (some output) time) :
    IntervalRowsRun (intervalRowsCfg (some intervalRowsChildStart) {held with input := input})
      (intervalRowsCfg (some .inspect) {held with flag := output}) time := by
  have move {a b : IntervalRowsChild.Cfg} (step : IntervalRowsChild.step a = some b) :
      steinerUnaryIntervalRowsMachine.step (intervalRowsMounted held a) = some (intervalRowsMounted held b) := by
    have returned := intervalRowsChildTag.step_embedded_return .inspect (host := intervalRowsChildCode) (fun _ => rfl) step
    have lifted := StackIndexEmbedding.step_on intervalRowsChildSlots (base := intervalRowsChildCode) (intervalRowsTapes held)
      (intervalRowsChildTag.returningConfiguration .inspect a)
    rw [returned] at lifted
    rcases a with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some label => exact lifted
  have first := intervalRowsBoundary held live flag 5 .input rfl input intervalRowsChildStart (initList IntervalRowsChild input)
    rfl rfl (fun _ => rfl)
  have last := intervalRowsBoundary held live flag 0 .flag rfl output .inspect (haltList IntervalRowsChild output)
    rfl rfl (fun _ => rfl)
  have trace := iterate_map_some (intervalRowsMounted held) move run.steps run.evals_in_steps
  rw [first,last] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem intervalRowsEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private noncomputable def intervalRowsStepTime (size : ℕ) : ℕ :=
  steinerUnaryIntervalArcMachine_polytime.time.eval (2*size)+4*size+16

private noncomputable def intervalRowsStep {n : ℕ} (rows : List (Fin n × Fin n)) (demand edge : Fin n × Fin n)
    (pending output : List IntervalRowsSymbol) (size : ℕ)
    (fits : (encodeSteinerUnaryCutRowStream [edge]).length+(intervalRowsKey demand.1.val).length+
      (intervalRowsKey demand.2.val).length+(intervalRowsGraph rows).length+1 ≤ size) :
    let source := intervalRowsKey demand.1.val
    let target := intervalRowsKey demand.2.val
    let graph := intervalRowsGraph rows
    let key := encodeSteinerUnaryCutRowStream [edge]
    let keep := steinerIntervalArcDecision rows demand edge
    IntervalRowsRun (intervalRowsReady source target (key++pending) graph output)
      (intervalRowsReady source target pending graph (if keep then output++key else output)) (intervalRowsStepTime size) := by
  intro source target graph key keep
  let tailWord := intervalRowsKey edge.1.val
  let headWord := intervalRowsKey edge.2.val
  let input := encodeSteinerUnaryIntervalArc rows demand edge
  let p := steinerUnaryIntervalArcMachine_polytime.time
  let held := intervalRowsHeld source target pending graph output
  let saved := {held with candidate := key.reverse}
  let queued := {held with tail := tailWord.reverse,head := headWord.reverse,candidate := (tailWord++headWord).reverse}
  let payload := tailWord++(source++intervalRowsMark::(target++(headWord++intervalRowsMark::graph)))
  let staged := {held with input := payload,candidate := (tailWord++headWord).reverse}
  have keyShape : key = tailWord++headWord := intervalRowsArcOne edge
  have packet : input = payload := intervalRowsCallShape rows demand edge
  have prepare := intervalRowsLoadCandidate edge.1.val edge.2.val source target pending graph output
  change IntervalRowsRun (intervalRowsReady source target ((tailWord++headWord)++pending) graph output)
    (intervalRowsCfg (some (.move .copyGraph)) queued) (tailWord++headWord).length at prepare
  have feed := intervalRowsFeedPacket tailWord headWord source target pending graph output
  change IntervalRowsRun (intervalRowsCfg (some (.move .copyGraph)) queued) (intervalRowsCfg (some intervalRowsChildStart) staged)
    ((tailWord++headWord).length+2*(source.length+target.length+graph.length)+10) at feed
  dsimp only [queued,staged] at prepare feed
  rw [← keyShape] at prepare feed
  rw [← packet] at feed
  have test := steinerUnaryIntervalArcMachine_polytime.outputsFun ⟨n,rows,demand,edge⟩
  change TM2OutputsInTime IntervalRowsChild (input.map id) (some ([steinerGraphSeedWordSymbol (some keep)].map id))
    (p.eval input.length) at test
  simp only [List.map_id] at test
  have call := intervalRowsRunChild saved rfl rfl test
  have collect := intervalRowsApply keep source target pending graph output key
  apply intervalRowsWithin (intervalRowsThen (intervalRowsThen (intervalRowsThen prepare feed) call) collect)
  have sizeEq : input.length = key.length+source.length+target.length+graph.length+2 := by
    rw [packet]; simp only [payload,List.length_append,List.length_cons]
    rw [keyShape,List.length_append]
    omega
  change key.length+source.length+target.length+graph.length+1 ≤ size at fits
  have inputFits : input.length ≤ 2*size := by omega
  have testBound := intervalRowsEvalMono p inputFits
  change p.eval input.length ≤ p.eval (2*size) at testBound
  change key.length+(key.length+2*(source.length+target.length+graph.length)+10)+p.eval input.length+(2*key.length+3) ≤
    p.eval (2*size)+4*size+16
  omega

private theorem intervalRowsFilteredCons {n : ℕ} (edge : Fin n × Fin n) (pending : List (Fin n × Fin n))
    (keep : (Fin n × Fin n) → Bool) : encodeSteinerUnaryCutRowStream ((edge::pending).filter keep) =
      if keep edge then encodeSteinerUnaryCutRowStream [edge]++encodeSteinerUnaryCutRowStream (pending.filter keep)
      else encodeSteinerUnaryCutRowStream (pending.filter keep) := by
  rw [List.filter_cons]
  split
  · exact intervalRowsArcCons edge _
  · rfl

private noncomputable def intervalRowsLoop {n : ℕ} (rows : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (pending : List (Fin n × Fin n)) (output : List IntervalRowsSymbol) (size : ℕ)
    (fits : (intervalRowsKey demand.1.val).length+(intervalRowsKey demand.2.val).length+(intervalRowsGraph rows).length+
      output.length+(encodeSteinerUnaryCutRowStream pending).length+1 ≤ size) :
    let source := intervalRowsKey demand.1.val
    let target := intervalRowsKey demand.2.val
    let graph := intervalRowsGraph rows
    IntervalRowsRun (intervalRowsReady source target (encodeSteinerUnaryCutRowStream pending) graph output)
      (haltList steinerUnaryIntervalRowsMachine
        (output++encodeSteinerUnaryCutRowStream (pending.filter (steinerIntervalArcDecision rows demand))))
      (pending.length*intervalRowsStepTime size+size+5) := by
  intro source target graph
  induction pending generalizing output with
  | nil =>
    let P : List IntervalRowsSymbol := encodeSteinerUnaryCutRowStream (n := n) []
    change IntervalRowsRun (intervalRowsReady source target P graph output)
      (haltList steinerUnaryIntervalRowsMachine (output++P)) _
    have empty : P = [] := rfl
    rw [empty,List.append_nil]
    apply intervalRowsWithin (intervalRowsDone source target graph output)
    change source.length+target.length+graph.length+output.length+P.length+1 ≤ size at fits
    simp only [empty,List.length_nil,Nat.zero_mul,Nat.zero_add] at fits ⊢
    omega
  | cons edge pending ih =>
    let F := steinerIntervalArcDecision rows demand
    let K := encodeSteinerUnaryCutRowStream [edge]
    let P := encodeSteinerUnaryCutRowStream pending
    let R := encodeSteinerUnaryCutRowStream (edge::pending)
    let next := if F edge then output++K else output
    have split : R = K++P := intervalRowsArcCons edge pending
    have originalSize : R.length = K.length+P.length := by rw [split,List.length_append]
    change source.length+target.length+graph.length+output.length+R.length+1 ≤ size at fits
    have stepFits : K.length+source.length+target.length+graph.length+1 ≤ size := by omega
    have nextFits : source.length+target.length+graph.length+next.length+P.length+1 ≤ size := by
      by_cases keep : F edge = true <;> simp only [next,keep,Bool.false_eq_true,ite_true,ite_false,List.length_append] <;> omega
    have one := intervalRowsStep rows demand edge P output size stepFits
    have rest := ih next nextFits
    have resultShape : output++encodeSteinerUnaryCutRowStream ((edge::pending).filter F) =
        next++encodeSteinerUnaryCutRowStream (pending.filter F) := by
      rw [intervalRowsFilteredCons]
      by_cases keep : F edge = true <;> simp only [next,keep,Bool.false_eq_true,ite_true,ite_false,List.append_assoc,K]
    change IntervalRowsRun (intervalRowsReady source target R graph output)
      (haltList steinerUnaryIntervalRowsMachine (output++encodeSteinerUnaryCutRowStream ((edge::pending).filter F))) _
    rw [split,resultShape]
    apply intervalRowsWithin (intervalRowsThen one rest)
    simp only [List.length_cons,Nat.succ_mul]
    omega

/-- Include the indexed calls and linear framing and output handling. -/
noncomputable def steinerUnaryIntervalRowsTime (size : ℕ) : ℕ :=
  size*intervalRowsStepTime size+3*size+7

/-- The native loop emits the exact ordered restriction of the original arc stream. -/
noncomputable def steinerUnaryIntervalRowsMachine_run {n : ℕ} (rows : List (Fin n × Fin n)) (demand : Fin n × Fin n) :
    let input := encodeSteinerUnaryIntervalRows rows demand
    TM2OutputsInTime steinerUnaryIntervalRowsMachine input (some (steinerUnaryIntervalRowsAnswer rows demand))
      (steinerUnaryIntervalRowsTime input.length) := by
  let I := encodeSteinerUnaryIntervalRows rows demand
  let X := I.length
  let S := intervalRowsKey demand.1.val
  let T := intervalRowsKey demand.2.val
  let K := encodeSteinerUnaryCutRowStream rows
  let G := intervalRowsGraph rows
  have size : X = S.length+T.length+K.length+G.length+1 := by
    change (S++(T++(K++intervalRowsMark::G))).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have frame : S.length+T.length+G.length+([] : List IntervalRowsSymbol).length+K.length+1 ≤ X := by
    simp only [List.length_nil]
    omega
  have count : rows.length ≤ K.length := intervalRowsCount rows
  have rowsFit : rows.length ≤ X := by omega
  have prepare := intervalRowsPrepare demand.1.val demand.2.val K G (intervalRowsNoMark rows)
  have loop := intervalRowsLoop rows demand rows [] X frame
  simp only [List.nil_append] at loop
  change TM2OutputsInTime steinerUnaryIntervalRowsMachine I (some (steinerUnaryIntervalRowsAnswer rows demand))
    (steinerUnaryIntervalRowsTime X)
  apply intervalRowsWithin (intervalRowsThen prepare loop)
  have steps := Nat.mul_le_mul_right (intervalRowsStepTime X) rowsFit
  change 2*X+2+(rows.length*intervalRowsStepTime X+X+5) ≤ X*intervalRowsStepTime X+3*X+7
  omega

/-- One polynomial for arbitrary original graph order, including repeated arcs. -/
noncomputable def steinerUnaryIntervalRowsMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × (Fin n × Fin n) => encodeSteinerUnaryIntervalRows input.2.1 input.2.2)
      id (fun input => steinerUnaryIntervalRowsAnswer input.2.1 input.2.2) where
  tm := steinerUnaryIntervalRowsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*(steinerUnaryIntervalArcMachine_polytime.time.comp (Polynomial.C 2*Polynomial.X)+
    Polynomial.C 4*Polynomial.X+Polynomial.C 16)+Polynomial.C 3*Polynomial.X+Polynomial.C 7
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryIntervalRowsTime,intervalRowsStepTime] using
      steinerUnaryIntervalRowsMachine_run input.2.1 input.2.2

/-- Test a separate candidate list against one unchanged original graph. -/
def encodeSteinerUnaryIntervalCandidates {n : ℕ} (graph candidates : List (Fin n × Fin n)) (demand : Fin n × Fin n) :
    List IntervalRowsSymbol :=
  intervalRowsKey demand.1.val++(intervalRowsKey demand.2.val++
    (encodeSteinerUnaryCutRowStream candidates++intervalRowsMark::intervalRowsGraph graph))

/-- Give the passing candidates in their supplied order. -/
def steinerUnaryIntervalCandidatesAnswer {n : ℕ} (graph candidates : List (Fin n × Fin n)) (demand : Fin n × Fin n) :
    List IntervalRowsSymbol :=
  encodeSteinerUnaryCutRowStream (candidates.filter (steinerIntervalArcDecision graph demand))

/-- The same native interval loop handles independent candidate and graph fields. -/
noncomputable def steinerUnaryIntervalRowsMachine_run_candidates {n : ℕ} (graph candidates : List (Fin n × Fin n))
    (demand : Fin n × Fin n) :
    let input := encodeSteinerUnaryIntervalCandidates graph candidates demand
    TM2OutputsInTime steinerUnaryIntervalRowsMachine input (some (steinerUnaryIntervalCandidatesAnswer graph candidates demand))
      (steinerUnaryIntervalRowsTime input.length) := by
  intro input
  let size := input.length
  let source := intervalRowsKey demand.1.val
  let target := intervalRowsKey demand.2.val
  let pending := encodeSteinerUnaryCutRowStream candidates
  let rows := intervalRowsGraph graph
  have inputSize : size = source.length+target.length+pending.length+rows.length+1 := by
    change (source++(target++(pending++intervalRowsMark::rows))).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have frame : source.length+target.length+rows.length+([] : List IntervalRowsSymbol).length+pending.length+1 ≤ size := by
    simp only [List.length_nil]
    omega
  have count : candidates.length ≤ pending.length := intervalRowsCount candidates
  have fits : candidates.length ≤ size := by omega
  have prepare := intervalRowsPrepare demand.1.val demand.2.val pending rows (intervalRowsNoMark candidates)
  have loop := intervalRowsLoop graph demand candidates [] size frame
  simp only [List.nil_append] at loop
  change TM2OutputsInTime steinerUnaryIntervalRowsMachine input (some (steinerUnaryIntervalCandidatesAnswer graph candidates demand))
    (steinerUnaryIntervalRowsTime size)
  apply intervalRowsWithin (intervalRowsThen prepare loop)
  have steps := Nat.mul_le_mul_right (intervalRowsStepTime size) fits
  change 2*size+2+(candidates.length*intervalRowsStepTime size+size+5) ≤ size*intervalRowsStepTime size+3*size+7
  omega

/-- The candidate version uses the same polynomial as the original interval restriction. -/
noncomputable def steinerUnaryIntervalRowsMachine_candidates_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × (Fin n × Fin n) =>
        encodeSteinerUnaryIntervalCandidates input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryIntervalCandidatesAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryIntervalRowsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryIntervalRowsMachine_polytime.time
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,steinerUnaryIntervalRowsMachine_polytime,Polynomial.eval_comp,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,steinerUnaryIntervalRowsTime,intervalRowsStepTime] using
      steinerUnaryIntervalRowsMachine_run_candidates input.2.1 input.2.2.1 input.2.2.2

/-- Keep exactly the supplied vertices in the original demand's reachability interval. -/
def steinerIntervalVertices {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n) (candidates : List (Fin n)) :
    List (Fin n) :=
  candidates.filter (fun v => decide (v ∈ reachInterval graph.toFinset demand))

/-- Supply vertices as diagonal candidates to the exact native interval loop. -/
def encodeSteinerUnaryIntervalVertices {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n) (candidates : List (Fin n)) :
    List IntervalRowsSymbol :=
  encodeSteinerUnaryIntervalCandidates graph (candidates.map (fun v => (v,v))) demand

/-- The returned diagonal rows encode the exact ordered interval vertices. -/
noncomputable def steinerUnaryIntervalRowsMachine_run_vertices {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (candidates : List (Fin n)) :
    let input := encodeSteinerUnaryIntervalVertices graph demand candidates
    let output := encodeSteinerUnaryCutRowStream ((steinerIntervalVertices graph demand candidates).map (fun v => (v,v)))
    TM2OutputsInTime steinerUnaryIntervalRowsMachine input (some output) (steinerUnaryIntervalRowsTime input.length) := by
  intro input output
  have filtered : (candidates.map (fun v => (v,v))).filter (steinerIntervalArcDecision graph demand) =
      (steinerIntervalVertices graph demand candidates).map (fun v => (v,v)) := by
    rw [List.filter_map]
    simp only [steinerIntervalVertices,Function.comp_def,steinerIntervalArcDecision_diagonal]
  have runs := steinerUnaryIntervalRowsMachine_run_candidates graph (candidates.map (fun v => (v,v))) demand
  change TM2OutputsInTime steinerUnaryIntervalRowsMachine input
    (some (encodeSteinerUnaryCutRowStream ((candidates.map (fun v => (v,v))).filter (steinerIntervalArcDecision graph demand))))
    (steinerUnaryIntervalRowsTime input.length) at runs
  simpa only [filtered] using runs

/-- Testing all original vertices gives exactly the interval cardinality used in the thickness threshold. -/
theorem steinerIntervalVertices_finRange_length {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n) :
    (steinerIntervalVertices graph demand (List.finRange n)).length = (reachInterval graph.toFinset demand).card := by
  let passing := steinerIntervalVertices graph demand (List.finRange n)
  have distinct : passing.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have same : passing.toFinset = reachInterval graph.toFinset demand := by
    ext v
    simp [passing,steinerIntervalVertices]
  change passing.length = _
  rw [← List.toFinset_card_of_nodup distinct,same]

/-- From nondecreasing sampled vertices, the first passing one is the formalization's least eligible hub. -/
theorem steinerIntervalVertices_head?_eq_hitHub {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (samples : List (Fin n)) (ordered : samples.Pairwise (· ≤ ·)) :
    (steinerIntervalVertices graph demand samples).head? = hitHub graph.toFinset samples.toFinset demand := by
  let allowed := samples.toFinset ∩ reachInterval graph.toFinset demand
  let meets := steinerIntervalVertices graph demand samples
  have mem (v : Fin n) : v ∈ meets ↔ v ∈ allowed := by
    simp only [meets,steinerIntervalVertices,List.mem_filter,decide_eq_true_eq,allowed,Finset.mem_inter,List.mem_toFinset]
  have sorted : meets.Pairwise (· ≤ ·) := ordered.sublist List.filter_sublist
  change meets.head? = least? allowed
  cases shape : meets with
  | nil =>
    have empty : allowed = ∅ := by
      ext v
      rw [← mem,shape]
      simp
    exact (least?_eq_none.mpr empty).symm
  | cons first later =>
    have present : first ∈ allowed := (mem first).mp (shape.symm ▸ List.mem_cons_self)
    obtain ⟨minimum,lookup⟩ := least?_some ⟨first,present⟩
    have minimumIn : minimum ∈ first::later := shape ▸ (mem minimum).mpr (least?_mem lookup)
    have lower : minimum ≤ first := least?_le lookup present
    have upper : first ≤ minimum := by
      rw [shape,List.pairwise_cons] at sorted
      rcases List.mem_cons.mp minimumIn with same | inLater
      · simp only [same,le_refl]
      · exact sorted.1 minimum inLater
    simp only [lookup,List.head?_cons,le_antisymm lower upper]

end OnlineReachabilityPreservers
