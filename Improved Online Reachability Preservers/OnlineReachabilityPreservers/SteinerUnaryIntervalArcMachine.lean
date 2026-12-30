import OnlineReachabilityPreservers.SteinerBinaryIntervalWork
import OnlineReachabilityPreservers.SteinerUnaryGraphShortestPathMachine

/-! Use two exact native reachability results to decide one original interval arc. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- An original edge is in the interval exactly when its tail is reachable and its head can reach the target. -/
theorem mem_intervalArcs_iff_endReach {n : ℕ} (graph : Arcs (Fin n)) (demand edge : Fin n × Fin n) :
    edge ∈ intervalArcs graph demand ↔ edge ∈ graph ∧ Reach graph demand.1 edge.1 ∧ Reach graph edge.2 demand.2 := by
  constructor
  · intro inside
    obtain ⟨existsArc,tail,head⟩ := Finset.mem_filter.mp inside
    exact ⟨existsArc,(mem_reachInterval.mp tail).1,(mem_reachInterval.mp head).2⟩
  · rintro ⟨existsArc,tail,head⟩
    have step : Edge graph edge.1 edge.2 := existsArc
    exact Finset.mem_filter.mpr
      ⟨existsArc,mem_reachInterval.mpr ⟨tail,head.head step⟩,mem_reachInterval.mpr ⟨tail.tail step,head⟩⟩

private theorem intervalArcReached {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    (!(steinerUnaryGraphShortestPathAnswer rows source target).isEmpty) = true ↔ Reach rows.toFinset source target := by
  rcases steinerUnaryGraphShortestPathAnswer_spec rows source target with ⟨empty,unreachable⟩ | ⟨path,shape,walk,_,_⟩
  · rw [empty]
    simp [unreachable]
  · rw [shape]
    simp [encodeSteinerUnaryScoredPathAnswer,walk.1.reachable]

/-- Test reachability from the demand source to the tail and from the head to the demand target. -/
def steinerIntervalArcDecision {n : ℕ} (rows : List (Fin n × Fin n)) (demand edge : Fin n × Fin n) : Bool :=
  !(steinerUnaryGraphShortestPathAnswer rows demand.1 edge.1).isEmpty &&
    !(steinerUnaryGraphShortestPathAnswer rows edge.2 demand.2).isEmpty

theorem steinerIntervalArcDecision_spec {n : ℕ} (rows : List (Fin n × Fin n)) (demand edge : Fin n × Fin n)
    (original : edge ∈ rows) : steinerIntervalArcDecision rows demand edge = true ↔ edge ∈ intervalArcs rows.toFinset demand := by
  have existsArc : edge ∈ rows.toFinset := List.mem_toFinset.mpr original
  rw [steinerIntervalArcDecision,Bool.and_eq_true,intervalArcReached,intervalArcReached,mem_intervalArcs_iff_endReach]
  exact (and_iff_right existsArc).symm

/-- Keep each passing occurrence in its original order. -/
def steinerIntervalArcRows {n : ℕ} (rows : List (Fin n × Fin n)) (demand : Fin n × Fin n) : List (Fin n × Fin n) :=
  rows.filter (steinerIntervalArcDecision rows demand)

theorem steinerIntervalArcRows_filter {n : ℕ} (rows : List (Fin n × Fin n)) (demand : Fin n × Fin n) :
    steinerIntervalArcRows rows demand = rows.filter fun edge => decide (edge ∈ intervalArcs rows.toFinset demand) := by
  unfold steinerIntervalArcRows
  apply List.filter_congr
  intro edge original
  have ready := steinerIntervalArcDecision_spec rows demand edge original
  cases flag : steinerIntervalArcDecision rows demand edge with
  | false =>
    have absent : edge ∉ intervalArcs rows.toFinset demand := by
      intro there
      have found := ready.mpr there
      rw [flag] at found
      contradiction
    exact (decide_eq_false absent).symm
  | true => exact (decide_eq_true (ready.mp flag)).symm

theorem steinerIntervalArcRows_toFinset {n : ℕ} (rows : List (Fin n × Fin n)) (demand : Fin n × Fin n) :
    (steinerIntervalArcRows rows demand).toFinset = intervalArcs rows.toFinset demand := by
  ext edge
  rw [steinerIntervalArcRows_filter,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp fun h => List.mem_toFinset.mp (intervalArcs_subset _ _ h)

/-- The two reachability tests give the exact ordered metered interval. -/
theorem steinerIntervalArcRows_binary {n : ℕ} (rows : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (code : Fin n → List Bool) (injective : Function.Injective code) (width : ℕ) (bounded : ∀ v, (code v).length ≤ width) :
    (binaryDemandIntervalArcsWithWork (binaryEncodeArcs code rows) (code demand.1) (code demand.2) n).1 =
      binaryEncodeArcs code (steinerIntervalArcRows rows demand) := by
  rw [steinerIntervalArcRows_filter]
  simpa only [Fintype.card_fin] using (binaryDemandIntervalArcsWithWork_spec code injective width bounded rows demand).1

private abbrev IntervalArcSymbol := SteinerGraphSeedStartSymbol
private def intervalArcMark : IntervalArcSymbol := Sum.inl ()
private def intervalArcFlag (keep : Bool) : IntervalArcSymbol := steinerGraphSeedWordSymbol (some keep)
private def intervalArcKeys {n : ℕ} (source target : Fin n) : List IntervalArcSymbol :=
  (encodeSteinerUnaryRoundPriorVector [target.val,source.val]).map (Sum.inr ∘ Sum.inr)
private def intervalArcGraph {n : ℕ} (rows : List (Fin n × Fin n)) : List IntervalArcSymbol :=
  (encodeSteinerUnaryGraphHopCodes rows).map (Sum.inr ∘ Sum.inr)

private theorem intervalArcQueryShape {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    encodeSteinerUnaryGraphShortestPath rows source target = intervalArcKeys source target++intervalArcGraph rows := by
  simp only [encodeSteinerUnaryGraphShortestPath,encodeSteinerUnaryGraphHopLookup,intervalArcKeys,intervalArcGraph,List.map_append]
  rfl

private theorem intervalArcKeysNoMark {n : ℕ} (source target : Fin n) :
    ∀ symbol ∈ intervalArcKeys source target, symbol ≠ intervalArcMark := by
  intro symbol member
  obtain ⟨digit,_,rfl⟩ := List.mem_map.mp member
  intro same
  cases same

/-- Two query key words are followed by a single shared original graph. -/
def encodeSteinerUnaryIntervalArc {n : ℕ} (rows : List (Fin n × Fin n))
    (demand edge : Fin n × Fin n) : List IntervalArcSymbol :=
  intervalArcKeys demand.1 edge.1++intervalArcMark::(intervalArcKeys edge.2 demand.2++intervalArcMark::intervalArcGraph rows)

/-- One flag records the conjunction of the exact two reachability results. -/
def steinerUnaryIntervalArcAnswer {n : ℕ} (rows : List (Fin n × Fin n)) (demand edge : Fin n × Fin n) : List IntervalArcSymbol :=
  [intervalArcFlag (steinerIntervalArcDecision rows demand edge)]

private abbrev IntervalArcChild := steinerUnaryGraphShortestPathMachine
private instance : Fintype IntervalArcChild.Λ := IntervalArcChild.ΛFin
private instance : Fintype IntervalArcChild.σ := IntervalArcChild.σFin

private inductive IntervalArcQuery where
  | first | second (firstFound : Bool)
  deriving Fintype

private inductive IntervalArcMove where
  | archiveGraph | feedGraph (query : IntervalArcQuery) | feedKeys (query : IntervalArcQuery)
  | clearFirst (found : Bool) | clearSecond (found : Bool)
  deriving Fintype

private inductive IntervalArcLabel where
  | keys (second : Bool) | move (part : IntervalArcMove) | inspect (query : IntervalArcQuery) | emit (found : Bool)
  | search (query : IntervalArcQuery) (label : IntervalArcChild.Λ)
  deriving Fintype

private inductive IntervalArcPort where
  | input | answer | first | second | firstGraph | secondGraph
  deriving DecidableEq

private def intervalArcSlot : IntervalArcPort → Fin 36
  | .input => 5
  | .answer => 0
  | .first => 32
  | .second => 33
  | .firstGraph => 34
  | .secondGraph => 35

private abbrev IntervalArcRegister := Option IntervalArcSymbol × IntervalArcChild.σ
private abbrev IntervalArcCode := StackMachineTag.Program (Fin 36) IntervalArcSymbol IntervalArcLabel IntervalArcRegister

private def intervalArcInitial : IntervalArcRegister := (none,IntervalArcChild.initialState)
private def intervalArcNext (label : IntervalArcLabel) : IntervalArcCode := load (fun _ => intervalArcInitial) (goto fun _ => label)
private def intervalArcStop : IntervalArcCode := load (fun _ => intervalArcInitial) halt
private def intervalArcPop (port : IntervalArcPort) (rest : IntervalArcCode) : IntervalArcCode :=
  pop (intervalArcSlot port) (fun _ symbol => (symbol,IntervalArcChild.initialState)) rest
private def intervalArcKeep (ports : List IntervalArcPort) (rest : IntervalArcCode) : IntervalArcCode :=
  ports.foldr (fun port code => push (intervalArcSlot port) (fun r => r.1.getD intervalArcMark) code) rest

private def intervalArcKeyPort (second : Bool) : IntervalArcPort := if second then .second else .first
private def intervalArcKeyAfter (second : Bool) : IntervalArcLabel :=
  if second then .move .archiveGraph else .keys true

private def intervalArcSource : IntervalArcMove → IntervalArcPort
  | .archiveGraph => .input
  | .feedGraph .first => .firstGraph
  | .feedGraph (.second _) => .secondGraph
  | .feedKeys .first => .first
  | .feedKeys (.second _) => .second
  | .clearFirst _ | .clearSecond _ => .answer

private def intervalArcDestination : IntervalArcMove → List IntervalArcPort
  | .archiveGraph => [.firstGraph,.secondGraph]
  | .feedGraph _ | .feedKeys _ => [.input]
  | .clearFirst _ | .clearSecond _ => []

private def intervalArcChildStart (query : IntervalArcQuery) : IntervalArcLabel := .search query IntervalArcChild.main

private def intervalArcAfter : IntervalArcMove → Option IntervalArcLabel
  | .archiveGraph => some (.move (.feedGraph .first))
  | .feedGraph query => some (.move (.feedKeys query))
  | .feedKeys query => some (intervalArcChildStart query)
  | .clearFirst found => some (.move (.feedGraph (.second found)))
  | .clearSecond found => some (.emit found)

private def intervalArcInspected : IntervalArcQuery → Bool → IntervalArcMove
  | .first, found => .clearFirst found
  | .second firstFound, found => .clearSecond (firstFound && found)

private def intervalArcTag (query : IntervalArcQuery) :
    StackMachineTag IntervalArcSymbol IntervalArcSymbol IntervalArcChild.Λ IntervalArcLabel
      IntervalArcChild.σ IntervalArcRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .search query
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def intervalArcSlots : Fin 32 ↪ Fin 36 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 36 → ℕ) same)

private def intervalArcChildCode : IntervalArcLabel →
    StackMachineTag.Program (Fin 32) IntervalArcSymbol IntervalArcLabel IntervalArcRegister
  | .search query label => (intervalArcTag query).returningStatement (.inspect query) (IntervalArcChild.m label)
  | _ => halt

private def intervalArcProgram : IntervalArcLabel → IntervalArcCode
  | .keys second => intervalArcPop .input <|
      branch (fun r => decide (r.1 = some intervalArcMark)) (intervalArcNext (intervalArcKeyAfter second))
        (intervalArcKeep [intervalArcKeyPort second] (intervalArcNext (.keys second)))
  | .move part => intervalArcPop (intervalArcSource part) <|
      branch (fun r => r.1.isSome)
        (intervalArcKeep (intervalArcDestination part) (intervalArcNext (.move part)))
        ((intervalArcAfter part).elim intervalArcStop intervalArcNext)
  | .inspect query => intervalArcPop .answer <|
      branch (fun r => r.1.isSome) (intervalArcNext (.move (intervalArcInspected query true)))
        (intervalArcNext (.move (intervalArcInspected query false)))
  | .search query label => StackIndexEmbedding.statement intervalArcSlots (intervalArcChildCode (.search query label))
  | .emit found => push (intervalArcSlot .answer) (fun _ => intervalArcFlag found) intervalArcStop

/-- Two native searches use the same original graph and return one interval flag. -/
abbrev steinerUnaryIntervalArcMachine : FinTM2 where
  K := Fin 36
  k₀ := 5
  k₁ := 0
  Γ _ := IntervalArcSymbol
  Λ := IntervalArcLabel
  main := .keys false
  σ := IntervalArcRegister
  initialState := intervalArcInitial
  m := intervalArcProgram

@[ext]
private structure IntervalArcWords where
  input : List IntervalArcSymbol := []
  answer : List IntervalArcSymbol := []
  first : List IntervalArcSymbol := []
  second : List IntervalArcSymbol := []
  firstGraph : List IntervalArcSymbol := []
  secondGraph : List IntervalArcSymbol := []

private def intervalArcGet (words : IntervalArcWords) : IntervalArcPort → List IntervalArcSymbol
  | .input => words.input
  | .answer => words.answer
  | .first => words.first
  | .second => words.second
  | .firstGraph => words.firstGraph
  | .secondGraph => words.secondGraph

private def intervalArcPut (words : IntervalArcWords) (port : IntervalArcPort) (word : List IntervalArcSymbol) : IntervalArcWords :=
  match port with
  | .input => {words with input := word}
  | .answer => {words with answer := word}
  | .first => {words with first := word}
  | .second => {words with second := word}
  | .firstGraph => {words with firstGraph := word}
  | .secondGraph => {words with secondGraph := word}

private def intervalArcTapes (words : IntervalArcWords) (i : Fin 36) : List IntervalArcSymbol :=
  if i = 5 then words.input else if i = 0 then words.answer else if i = 32 then words.first
  else if i = 33 then words.second else if i = 34 then words.firstGraph else if i = 35 then words.secondGraph else []

private def intervalArcCfg (label : Option IntervalArcLabel) (words : IntervalArcWords) : steinerUnaryIntervalArcMachine.Cfg :=
  ⟨label,intervalArcInitial,intervalArcTapes words⟩

private abbrev IntervalArcRun (a b : steinerUnaryIntervalArcMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryIntervalArcMachine.step a (some b) time

private def intervalArcOne {a b : steinerUnaryIntervalArcMachine.Cfg}
    (step : steinerUnaryIntervalArcMachine.step a = some b) : IntervalArcRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def intervalArcThen {a b c : steinerUnaryIntervalArcMachine.Cfg} {x y : ℕ}
    (first : IntervalArcRun a b x) (second : IntervalArcRun b c y) : IntervalArcRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def intervalArcWithin {a b : steinerUnaryIntervalArcMachine.Cfg} {x y : ℕ}
    (run : IntervalArcRun a b x) (fits : x ≤ y) : IntervalArcRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem intervalArcRead (words : IntervalArcWords) (port : IntervalArcPort) :
    intervalArcTapes words (intervalArcSlot port) = intervalArcGet words port := by
  cases port <;> rfl

private theorem intervalArcWrite (words : IntervalArcWords) (port : IntervalArcPort) (data : List IntervalArcSymbol) :
    Function.update (intervalArcTapes words) (intervalArcSlot port) data =
      intervalArcTapes (intervalArcPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem intervalArcGetPut (words : IntervalArcWords) (port read : IntervalArcPort) (data : List IntervalArcSymbol) :
    intervalArcGet (intervalArcPut words port data) read = if read = port then data else intervalArcGet words read := by
  cases port <;> cases read <;> rfl

private theorem intervalArcPutPut (words : IntervalArcWords) (port : IntervalArcPort)
    (first second : List IntervalArcSymbol) :
    intervalArcPut (intervalArcPut words port first) port second = intervalArcPut words port second := by
  cases port <;> rfl

private theorem intervalArcWordsEq {a b : IntervalArcWords} (equal : ∀ port, intervalArcGet a port = intervalArcGet b port) :
    a = b :=
  IntervalArcWords.ext (equal .input) (equal .answer) (equal .first) (equal .second) (equal .firstGraph) (equal .secondGraph)

private def intervalArcPrepend (ports : List IntervalArcPort) (data : List IntervalArcSymbol)
    (words : IntervalArcWords) : IntervalArcWords :=
  ports.foldl (fun ws port => intervalArcPut ws port (data++intervalArcGet ws port)) words

private theorem intervalArcPrependRead (ports : List IntervalArcPort) (unique : ports.Nodup)
    (data : List IntervalArcSymbol) (words : IntervalArcWords) (port : IntervalArcPort) :
    intervalArcGet (intervalArcPrepend ports data words) port =
      if port ∈ ports then data++intervalArcGet words port else intervalArcGet words port := by
  induction ports generalizing words with
  | nil => simp [intervalArcPrepend]
  | cons portHead rest ih =>
    let next := intervalArcPut words portHead (data++intervalArcGet words portHead)
    have separate := List.nodup_cons.mp unique
    change intervalArcGet (intervalArcPrepend rest data next) port =
      if port ∈ portHead::rest then data++intervalArcGet words port else intervalArcGet words port
    rw [ih separate.2,intervalArcGetPut]
    by_cases same : port = portHead
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem intervalArcPrependEmpty (ports : List IntervalArcPort) (unique : ports.Nodup) (words : IntervalArcWords) :
    intervalArcPrepend ports [] words = words := by
  apply intervalArcWordsEq
  intro port
  simp only [intervalArcPrependRead ports unique,List.nil_append,ite_self]

private theorem intervalArcPrependAppend (ports : List IntervalArcPort) (unique : ports.Nodup)
    (first second : List IntervalArcSymbol) (words : IntervalArcWords) :
    intervalArcPrepend ports first (intervalArcPrepend ports second words) = intervalArcPrepend ports (first++second) words := by
  apply intervalArcWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [intervalArcPrependRead ports unique,present,List.append_assoc]

private theorem intervalArcPrependWrite (ports : List IntervalArcPort) (unique : ports.Nodup)
    (part : IntervalArcPort) (apart : part ∉ ports) (prefixWord data : List IntervalArcSymbol) (words : IntervalArcWords) :
    intervalArcPrepend ports prefixWord (intervalArcPut words part data) =
      intervalArcPut (intervalArcPrepend ports prefixWord words) part data := by
  apply intervalArcWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [intervalArcPrependRead ports unique,intervalArcGetPut,apart]
  · simp [intervalArcPrependRead ports unique,intervalArcGetPut,same]

private theorem intervalArcKeepStepAux (ports : List IntervalArcPort) (symbol : IntervalArcSymbol)
    (rest : IntervalArcCode) (words : IntervalArcWords) :
    TM2.stepAux (intervalArcKeep ports rest)
        (some symbol,IntervalArcChild.initialState)
        (intervalArcTapes words) =
      TM2.stepAux rest
        (some symbol,IntervalArcChild.initialState)
        (intervalArcTapes (intervalArcPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (intervalArcKeep ports rest) _ (Function.update (intervalArcTapes words) (intervalArcSlot port)
        (symbol::intervalArcTapes words (intervalArcSlot port))) = _
    rw [intervalArcRead,intervalArcWrite]
    exact ih _

private theorem intervalArcMoveUnique (part : IntervalArcMove) : (intervalArcDestination part).Nodup := by
  cases part <;> decide +revert

private theorem intervalArcMoveApart (part : IntervalArcMove) : intervalArcSource part ∉ intervalArcDestination part := by
  cases part <;> decide +revert

private theorem intervalArcMoveOne (part : IntervalArcMove) (symbol : IntervalArcSymbol) (tail : List IntervalArcSymbol)
    (words : IntervalArcWords) :
    steinerUnaryIntervalArcMachine.step
      (intervalArcCfg (some (.move part)) (intervalArcPut words (intervalArcSource part) (symbol::tail))) =
      some (intervalArcCfg (some (.move part))
        (intervalArcPut (intervalArcPrepend (intervalArcDestination part) [symbol] words) (intervalArcSource part) tail)) := by
  change some (TM2.stepAux (intervalArcProgram (.move part)) intervalArcInitial
    (intervalArcTapes (intervalArcPut words (intervalArcSource part) (symbol::tail)))) = _
  simp only [intervalArcProgram,intervalArcPop,TM2.stepAux,intervalArcRead,intervalArcGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,intervalArcWrite,intervalArcPutPut]
  rw [intervalArcKeepStepAux,intervalArcPrependWrite _ (intervalArcMoveUnique part) _ (intervalArcMoveApart part)]
  rfl

private theorem intervalArcMoveLast (part : IntervalArcMove) (words : IntervalArcWords) :
    steinerUnaryIntervalArcMachine.step
      (intervalArcCfg (some (.move part)) (intervalArcPut words (intervalArcSource part) [])) =
      some (intervalArcCfg (intervalArcAfter part) (intervalArcPut words (intervalArcSource part) [])) := by
  change some (TM2.stepAux (intervalArcProgram (.move part)) intervalArcInitial
    (intervalArcTapes (intervalArcPut words (intervalArcSource part) []))) = _
  simp only [intervalArcProgram,intervalArcPop,TM2.stepAux,intervalArcRead,intervalArcGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,intervalArcWrite,intervalArcPutPut]
  cases intervalArcAfter part <;> rfl

private def intervalArcMove (part : IntervalArcMove) (word : List IntervalArcSymbol) (words : IntervalArcWords) :
    IntervalArcRun (intervalArcCfg (some (.move part)) (intervalArcPut words (intervalArcSource part) word))
      (intervalArcCfg (intervalArcAfter part) (intervalArcPut
        (intervalArcPrepend (intervalArcDestination part) word.reverse words) (intervalArcSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,intervalArcPrependEmpty _ (intervalArcMoveUnique part)]
    exact intervalArcOne (intervalArcMoveLast part words)
  | cons symbol word ih =>
    have first := intervalArcOne (intervalArcMoveOne part symbol word words)
    have all := intervalArcThen first (ih (intervalArcPrepend (intervalArcDestination part) [symbol] words))
    rw [intervalArcPrependAppend _ (intervalArcMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem intervalArcInit (word : List IntervalArcSymbol) :
    initList steinerUnaryIntervalArcMachine word = intervalArcCfg (some (.keys false)) {input := word} := by
  apply congrArg (fun stk : Fin 36 → List IntervalArcSymbol =>
    (⟨some (.keys false),intervalArcInitial,stk⟩ : steinerUnaryIntervalArcMachine.Cfg))
  funext i
  simp [steinerUnaryIntervalArcMachine,intervalArcTapes]

private theorem intervalArcHalt (word : List IntervalArcSymbol) :
    haltList steinerUnaryIntervalArcMachine word = intervalArcCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 36 → List IntervalArcSymbol =>
    (⟨none,intervalArcInitial,stk⟩ : steinerUnaryIntervalArcMachine.Cfg))
  funext i
  by_cases zero : i = 0
  · subst i; rfl
  · simp [steinerUnaryIntervalArcMachine,intervalArcTapes,zero]

private theorem intervalArcKeyApart (second : Bool) : IntervalArcPort.input ∉ [intervalArcKeyPort second] := by
  cases second <;> decide

private theorem intervalArcReadKey (second : Bool) (symbol : IntervalArcSymbol) (remaining : List IntervalArcSymbol)
    (words : IntervalArcWords) (different : symbol ≠ intervalArcMark) :
    steinerUnaryIntervalArcMachine.step (intervalArcCfg (some (.keys second)) {words with input := symbol::remaining}) =
      some (intervalArcCfg (some (.keys second))
        (intervalArcPut (intervalArcPrepend [intervalArcKeyPort second] [symbol] words) .input remaining)) := by
  change some (TM2.stepAux (intervalArcProgram (.keys second)) intervalArcInitial
    (intervalArcTapes (intervalArcPut words .input (symbol::remaining)))) = _
  simp only [intervalArcProgram,intervalArcPop,TM2.stepAux,intervalArcRead,intervalArcGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.some.injEq,different,decide_false,Bool.cond_false,
    intervalArcWrite,intervalArcPutPut]
  rw [intervalArcKeepStepAux,intervalArcPrependWrite _ (List.nodup_singleton _) _ (intervalArcKeyApart second)]
  rfl

private theorem intervalArcEndKeys (second : Bool) (remaining : List IntervalArcSymbol) (words : IntervalArcWords) :
    steinerUnaryIntervalArcMachine.step (intervalArcCfg (some (.keys second)) {words with input := intervalArcMark::remaining}) =
      some (intervalArcCfg (some (intervalArcKeyAfter second)) {words with input := remaining}) := by
  change some (⟨some (intervalArcKeyAfter second),intervalArcInitial,Function.update
    (intervalArcTapes {words with input := intervalArcMark::remaining}) (intervalArcSlot .input) remaining⟩ :
    steinerUnaryIntervalArcMachine.Cfg) = _
  rw [intervalArcWrite]
  rfl

private def intervalArcReadKeys (second : Bool) (data remaining : List IntervalArcSymbol) (words : IntervalArcWords)
    (noMark : ∀ symbol ∈ data, symbol ≠ intervalArcMark) :
    IntervalArcRun (intervalArcCfg (some (.keys second)) {words with input := data++intervalArcMark::remaining})
      (intervalArcCfg (some (intervalArcKeyAfter second))
        (intervalArcPut (intervalArcPrepend [intervalArcKeyPort second] data.reverse words) .input remaining))
      (data.length+1) := by
  induction data generalizing words with
  | nil =>
    rw [List.reverse_nil,intervalArcPrependEmpty _ (List.nodup_singleton _)]
    exact intervalArcOne (intervalArcEndKeys second remaining words)
  | cons symbol data ih =>
    have read := intervalArcOne (intervalArcReadKey second symbol (data++intervalArcMark::remaining) words
      (noMark symbol List.mem_cons_self))
    have tail := ih (intervalArcPrepend [intervalArcKeyPort second] [symbol] words)
      (fun other member => noMark other (List.mem_cons_of_mem _ member))
    have all := intervalArcThen read tail
    rw [intervalArcPrependAppend _ (List.nodup_singleton _)] at all
    simpa only [List.cons_append,List.reverse_cons,List.length_cons,Nat.add_comm] using all

private def intervalArcPrepare (keys₁ keys₂ graph : List IntervalArcSymbol)
    (firstKeys : ∀ symbol ∈ keys₁, symbol ≠ intervalArcMark) (secondKeys : ∀ symbol ∈ keys₂, symbol ≠ intervalArcMark) :
    IntervalArcRun (initList steinerUnaryIntervalArcMachine (keys₁++intervalArcMark::(keys₂++intervalArcMark::graph)))
      (intervalArcCfg (some (intervalArcChildStart .first))
        {input := keys₁++graph,second := keys₂.reverse,secondGraph := graph.reverse})
      (2*keys₁.length+keys₂.length+2*graph.length+5) := by
  have readFirst := intervalArcReadKeys false keys₁ (keys₂++intervalArcMark::graph) {} firstKeys
  have readSecond := intervalArcReadKeys true keys₂ graph {first := keys₁.reverse} secondKeys
  have archive := intervalArcMove .archiveGraph graph {first := keys₁.reverse,second := keys₂.reverse}
  have feedGraph := intervalArcMove (.feedGraph .first) graph.reverse
    {first := keys₁.reverse,second := keys₂.reverse,secondGraph := graph.reverse}
  have feedKeys := intervalArcMove (.feedKeys .first) keys₁.reverse
    {input := graph,second := keys₂.reverse,secondGraph := graph.reverse}
  simp only [intervalArcKeyAfter,intervalArcKeyPort,intervalArcPut,intervalArcGet,intervalArcPrepend,
    Bool.false_eq_true,ite_false,ite_true,List.foldl_cons,List.foldl_nil,List.append_nil] at readFirst readSecond
  simp only [intervalArcSource,intervalArcDestination,intervalArcAfter,intervalArcPut,intervalArcGet,intervalArcPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at archive feedGraph feedKeys
  rw [intervalArcInit]
  apply intervalArcWithin (intervalArcThen (intervalArcThen (intervalArcThen (intervalArcThen readFirst readSecond) archive) feedGraph) feedKeys)
  omega

private theorem intervalArcInspect (query : IntervalArcQuery) (path : List IntervalArcSymbol) (words : IntervalArcWords) :
    steinerUnaryIntervalArcMachine.step (intervalArcCfg (some (.inspect query)) {words with answer := path}) =
      some (intervalArcCfg (some (.move (intervalArcInspected query (!path.isEmpty)))) {words with answer := path.tail}) := by
  cases path <;>
    simp only [FinTM2.step,intervalArcCfg,TM2.step,intervalArcProgram,intervalArcPop,TM2.stepAux,intervalArcRead,
      intervalArcGet,intervalArcWrite,List.head?_nil,List.head?_cons,List.tail_nil,List.tail_cons,Option.isSome_none,
      Option.isSome_some,Bool.cond_true,Bool.cond_false,intervalArcNext,List.isEmpty_nil,List.isEmpty_cons] <;> rfl

private def intervalArcNextSearch (found : Bool) (tail keys graph : List IntervalArcSymbol) :
    IntervalArcRun (intervalArcCfg (some (.move (.clearFirst found)))
        {answer := tail,second := keys.reverse,secondGraph := graph.reverse})
      (intervalArcCfg (some (intervalArcChildStart (.second found))) {input := keys++graph})
      (tail.length+keys.length+graph.length+3) := by
  have clear := intervalArcMove (.clearFirst found) tail {second := keys.reverse,secondGraph := graph.reverse}
  have feedGraph := intervalArcMove (.feedGraph (.second found)) graph.reverse {second := keys.reverse}
  have feedKeys := intervalArcMove (.feedKeys (.second found)) keys.reverse {input := graph}
  simp only [intervalArcSource,intervalArcDestination,intervalArcAfter,intervalArcPut,intervalArcGet,intervalArcPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at clear feedGraph feedKeys
  apply intervalArcWithin (intervalArcThen (intervalArcThen clear feedGraph) feedKeys)
  omega

private theorem intervalArcEmit (found : Bool) : steinerUnaryIntervalArcMachine.step (intervalArcCfg (some (.emit found)) {}) =
    some (haltList steinerUnaryIntervalArcMachine [intervalArcFlag found]) := by
  rw [intervalArcHalt]
  change some (⟨none,intervalArcInitial,Function.update (intervalArcTapes {}) (intervalArcSlot .answer)
    [intervalArcFlag found]⟩ : steinerUnaryIntervalArcMachine.Cfg) = _
  rw [intervalArcWrite]
  rfl

private def intervalArcFinish (found : Bool) (tail : List IntervalArcSymbol) :
    IntervalArcRun (intervalArcCfg (some (.move (.clearSecond found))) {answer := tail})
      (haltList steinerUnaryIntervalArcMachine [intervalArcFlag found]) (tail.length+2) := by
  have clear := intervalArcMove (.clearSecond found) tail {}
  apply intervalArcWithin (intervalArcThen clear (intervalArcOne (intervalArcEmit found)))
  omega

private noncomputable def intervalArcMounted (query : IntervalArcQuery) (keys graph : List IntervalArcSymbol)
    (c : IntervalArcChild.Cfg) : steinerUnaryIntervalArcMachine.Cfg :=
  StackIndexEmbedding.configuration intervalArcSlots (intervalArcTapes {second := keys,secondGraph := graph})
    ((intervalArcTag query).returningConfiguration (.inspect query) c)

private theorem intervalArcHeldBelow (keys graph : List IntervalArcSymbol) (i : Fin 36) (below : i.val < 32) :
    intervalArcTapes {second := keys,secondGraph := graph} i = [] := by
  have apart (j : Fin 36) (above : 32 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [intervalArcTapes,apart 32 (by decide),apart 33 (by decide),apart 34 (by decide),apart 35 (by decide)]

private theorem intervalArcBoundary (query : IntervalArcQuery) (keys graph : List IntervalArcSymbol) (port : Fin 32)
    (hostPort : IntervalArcPort) (portEq : intervalArcSlots port = intervalArcSlot hostPort)
    (word : List IntervalArcSymbol) (label : IntervalArcLabel) (c : IntervalArcChild.Cfg)
    (atLabel : ((intervalArcTag query).returningConfiguration (.inspect query) c).l = some label)
    (atRegister : c.var = IntervalArcChild.initialState) (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    intervalArcMounted query keys graph c =
      intervalArcCfg (some label) (intervalArcPut {second := keys,secondGraph := graph} hostPort word) := by
  let held : IntervalArcWords := {second := keys,secondGraph := graph}
  have tapes : StackIndexEmbedding.tapesAt intervalArcSlots c.stk (intervalArcTapes held) =
      Function.update (intervalArcTapes held) (intervalArcSlots port) word := by
    funext i
    by_cases used : ∃ j, intervalArcSlots j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · have below : (intervalArcSlots j).val < 32 := j.isLt
        rw [ite_eq_right same,Function.update_of_ne (intervalArcSlots.injective.ne same),intervalArcHeldBelow keys graph _ below]
    · have outside : ∀ j, intervalArcSlots j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨((intervalArcTag query).returningConfiguration (.inspect query) c).l,(none,c.var),
    StackIndexEmbedding.tapesAt intervalArcSlots (fun i => (c.stk i).map id) (intervalArcTapes held)⟩ :
    steinerUnaryIntervalArcMachine.Cfg) = _
  simp only [List.map_id]
  rw [atLabel,atRegister,tapes,portEq,intervalArcWrite]
  rfl

private noncomputable def intervalArcRunChild (query : IntervalArcQuery) (keys graph : List IntervalArcSymbol)
    {input output : List IntervalArcSymbol} {time : ℕ} (run : TM2OutputsInTime IntervalArcChild input (some output) time) :
    IntervalArcRun (intervalArcCfg (some (intervalArcChildStart query)) {input := input,second := keys,secondGraph := graph})
      (intervalArcCfg (some (.inspect query)) {answer := output,second := keys,secondGraph := graph}) time := by
  have move {a b : IntervalArcChild.Cfg} (step : IntervalArcChild.step a = some b) :
      steinerUnaryIntervalArcMachine.step (intervalArcMounted query keys graph a) =
        some (intervalArcMounted query keys graph b) := by
    have returned := (intervalArcTag query).step_embedded_return (.inspect query) (host := intervalArcChildCode) (fun _ => rfl) step
    have lifted := StackIndexEmbedding.step_on intervalArcSlots (base := intervalArcChildCode)
      (intervalArcTapes {second := keys,secondGraph := graph}) ((intervalArcTag query).returningConfiguration (.inspect query) a)
    rw [returned] at lifted
    rcases a with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some label => exact lifted
  have first := intervalArcBoundary query keys graph 5 .input rfl input (intervalArcChildStart query)
    (initList IntervalArcChild input) rfl rfl (fun _ => rfl)
  have last := intervalArcBoundary query keys graph 0 .answer rfl output (.inspect query)
    (haltList IntervalArcChild output) rfl rfl (fun _ => rfl)
  have trace := iterate_map_some (intervalArcMounted query keys graph) move run.steps run.evals_in_steps
  rw [first,last] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem intervalArcEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private theorem intervalArcPathLength {n : ℕ} (path : List (Fin n × Fin n)) :
    (encodeSteinerUnaryArcRows (path.map steinerUnaryArcValues)).length ≤ 2*n*path.length := by
  induction path with
  | nil => simp [encodeSteinerUnaryArcRows,encodeSteinerUnaryEndpointValues]
  | cons arc path ih =>
    obtain ⟨first,last⟩ := arc
    have aFits := first.isLt
    have bFits := last.isLt
    simp only [List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,List.length_append,
      List.length_replicate,List.length_cons,Nat.mul_succ]
    omega

private theorem intervalArcAnswerLength {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) (size : ℕ)
    (verticesFit : n ≤ size) : (steinerUnaryGraphShortestPathAnswer rows source target).length ≤ 2*size*size+1 := by
  rcases steinerUnaryGraphShortestPathAnswer_spec rows source target with ⟨empty,_⟩ | ⟨path,shape,walk,length,_⟩
  · rw [empty]
    exact Nat.zero_le _
  · have pathFits : path.length ≤ size := by
      rw [length]
      exact ((hops_spec walk.1.reachable).1.trans (by simpa only [Fintype.card_fin] using verticesFit))
    have wordsFit := (intervalArcPathLength path).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 verticesFit) pathFits)
    rw [shape]
    simpa only [encodeSteinerUnaryScoredPathAnswer,List.length_cons,List.length_map] using Nat.succ_le_succ wordsFit

/-- Both searches, the shared graph copies and the discarded paths have a uniform bound. -/
noncomputable def steinerUnaryIntervalArcTime (size : ℕ) : ℕ :=
  2*steinerUnaryGraphShortestPathMachine_polytime.time.eval size+3*size+2*(2*size*size)+14

/-- Both directed endpoint queries use the same exact graph. -/
noncomputable def steinerUnaryIntervalArcMachine_run {n : ℕ} (rows : List (Fin n × Fin n)) (demand edge : Fin n × Fin n) :
    let input := encodeSteinerUnaryIntervalArc rows demand edge
    TM2OutputsInTime steinerUnaryIntervalArcMachine input (some (steinerUnaryIntervalArcAnswer rows demand edge))
      (steinerUnaryIntervalArcTime input.length) := by
  let I := encodeSteinerUnaryIntervalArc rows demand edge
  let X := I.length
  let K := intervalArcKeys demand.1 edge.1
  let L := intervalArcKeys edge.2 demand.2
  let G := intervalArcGraph rows
  let U := encodeSteinerUnaryGraphShortestPath rows demand.1 edge.1
  let V := encodeSteinerUnaryGraphShortestPath rows edge.2 demand.2
  let A := steinerUnaryGraphShortestPathAnswer rows demand.1 edge.1
  let B := steinerUnaryGraphShortestPathAnswer rows edge.2 demand.2
  let p := steinerUnaryGraphShortestPathMachine_polytime.time
  let firstFound := !A.isEmpty
  have uShape : U = K++G := intervalArcQueryShape rows demand.1 edge.1
  have vShape : V = L++G := intervalArcQueryShape rows edge.2 demand.2
  have size : X = K.length+L.length+G.length+2 := by
    change (K++intervalArcMark::(L++intervalArcMark::G)).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have graphSize : n ≤ G.length := by
    simp only [G,intervalArcGraph,encodeSteinerUnaryGraphHopCodes,List.length_map,encodeSteinerUnaryGraphQueryFrame,
      List.length_append,encodeSteinerUnaryArcEnumerationInput,List.length_replicate]
    omega
  have vertices : n ≤ X := by omega
  have uFits : U.length ≤ X := by rw [uShape,List.length_append]; omega
  have vFits : V.length ≤ X := by rw [vShape,List.length_append]; omega
  have tailFits (word : List IntervalArcSymbol) : word.tail.length ≤ word.length := by
    cases word with
    | nil => exact le_rfl
    | cons _ rest => exact Nat.le_succ rest.length
  have aFits := (tailFits A).trans (intervalArcAnswerLength rows demand.1 edge.1 X vertices)
  have bFits := (tailFits B).trans (intervalArcAnswerLength rows edge.2 demand.2 X vertices)
  have uTime := intervalArcEvalMono p uFits
  have vTime := intervalArcEvalMono p vFits
  change p.eval U.length ≤ p.eval X at uTime
  change p.eval V.length ≤ p.eval X at vTime
  have ready := intervalArcPrepare K L G (intervalArcKeysNoMark demand.1 edge.1) (intervalArcKeysNoMark edge.2 demand.2)
  rw [← uShape] at ready
  have next := intervalArcNextSearch firstFound A.tail L G
  rw [← vShape] at next
  have first := steinerUnaryGraphShortestPathMachine_polytime.outputsFun ⟨n,rows,demand.1,edge.1⟩
  have second := steinerUnaryGraphShortestPathMachine_polytime.outputsFun ⟨n,rows,edge.2,demand.2⟩
  change TM2OutputsInTime IntervalArcChild (U.map id) (some (A.map id)) (p.eval U.length) at first
  change TM2OutputsInTime IntervalArcChild (V.map id) (some (B.map id)) (p.eval V.length) at second
  simp only [List.map_id] at first second
  have firstSearch := intervalArcRunChild .first L.reverse G.reverse first
  have firstRead := intervalArcOne (intervalArcInspect .first A {second := L.reverse,secondGraph := G.reverse})
  have secondSearch := intervalArcRunChild (.second firstFound) [] [] second
  have secondRead := intervalArcOne (intervalArcInspect (.second firstFound) B {})
  have finish := intervalArcFinish (firstFound && !B.isEmpty) B.tail
  have all := intervalArcThen (intervalArcThen (intervalArcThen (intervalArcThen (intervalArcThen (intervalArcThen
    ready firstSearch) firstRead) next) secondSearch) secondRead) finish
  change TM2OutputsInTime steinerUnaryIntervalArcMachine I (some (steinerUnaryIntervalArcAnswer rows demand edge))
    (steinerUnaryIntervalArcTime X)
  apply intervalArcWithin all
  change 2*K.length+L.length+2*G.length+5+p.eval U.length+1+(A.tail.length+L.length+G.length+3)+
    p.eval V.length+1+(B.tail.length+2) ≤ 2*p.eval X+3*X+2*(2*X*X)+14
  omega

/-- The polynomial bounds the two reachability tests using the original single graph frame. -/
noncomputable def steinerUnaryIntervalArcMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n) =>
        encodeSteinerUnaryIntervalArc input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryIntervalArcAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryIntervalArcMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2*steinerUnaryGraphShortestPathMachine_polytime.time+Polynomial.C 3*Polynomial.X+
    Polynomial.C 2*(Polynomial.C 2*Polynomial.X*Polynomial.X)+Polynomial.C 14
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryIntervalArcTime] using steinerUnaryIntervalArcMachine_run input.2.1 input.2.2.1 input.2.2.2

/-- The two graph searches have this meaning for every supplied pair, including pairs absent from the graph. -/
theorem steinerIntervalArcDecision_endpoints {n : ℕ} (rows : List (Fin n × Fin n)) (demand ends : Fin n × Fin n) :
    steinerIntervalArcDecision rows demand ends = true ↔
      Reach rows.toFinset demand.1 ends.1 ∧ Reach rows.toFinset ends.2 demand.2 := by
  rw [steinerIntervalArcDecision,Bool.and_eq_true,intervalArcReached,intervalArcReached]

/-- A diagonal candidate tests interval membership for its vertex, without requiring a self arc. -/
theorem steinerIntervalArcDecision_diagonal {n : ℕ} (rows : List (Fin n × Fin n)) (demand : Fin n × Fin n) (v : Fin n) :
    steinerIntervalArcDecision rows demand (v,v) = decide (v ∈ reachInterval rows.toFinset demand) := by
  have checked : steinerIntervalArcDecision rows demand (v,v) = true ↔ v ∈ reachInterval rows.toFinset demand :=
    (steinerIntervalArcDecision_endpoints rows demand (v,v)).trans mem_reachInterval.symm
  cases tested : steinerIntervalArcDecision rows demand (v,v) with
  | false =>
    symm
    apply decide_eq_false
    intro inside
    have yes := checked.mpr inside
    rw [tested] at yes
    contradiction
  | true => exact (decide_eq_true (checked.mp tested)).symm

end OnlineReachabilityPreservers
