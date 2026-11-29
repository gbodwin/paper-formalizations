import OnlineReachabilityPreservers.SteinerBinaryCeilingDivisionLoopMachine
import OnlineReachabilityPreservers.SteinerBinaryWeightedCutWork
import OnlineReachabilityPreservers.SteinerUnaryArcQueryMachine

/-! Select the capacity of one free, paid or absent weighted network pair. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Free attachments take precedence. A paid pair uses capped division, and an absent pair has zero capacity. -/
def steinerWeightedCapacityWord {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) : List Bool :=
  if row.arc ∈ free then ceiling else
    match row.paid with
    | none => []
    | some (cost,state) => (binaryClippedWeightedCapacityWithWork cost state supply).1

/-- The exact capacity word agrees with the metered membership and division computation. -/
theorem steinerWeightedCapacityWord_binary {n labels : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) (code : Fin n → List Bool) (injective : Function.Injective code)
    (bounded : ∀ v, (code v).length ≤ labels) (matchLabels : row.labels = (code row.arc.1,code row.arc.2)) :
    (binaryWeightedCapacityAtWithWork (binaryEncodeArcs code free) ceiling supply row).1 =
      steinerWeightedCapacityWord free ceiling supply row := by
  have allowed := (binaryArcMemWithWork_spec code injective labels bounded row.arc free).1
  rw [← matchLabels] at allowed
  unfold binaryWeightedCapacityAtWithWork steinerWeightedCapacityWord
  dsimp only
  rw [allowed]
  by_cases attach : row.arc ∈ free
  · simp [attach]
  · simp [attach]
    cases row.paid <;> rfl

/-- With the represented pair and ceiling, the capacity is the exact clipped reference capacity. -/
theorem steinerWeightedCapacityWord_value {n labels costWidth amountWidth : ℕ} (edges : Arcs (Fin n))
    (weight charges : (Fin n × Fin n) → ℕ) (positive : ∀ e ∈ edges, 0 < weight e)
    (free : List (Fin n × Fin n)) (source target : Fin n) (supply : ℕ) (ceiling : List Bool)
    (supplyWord : binaryWordValue ceiling = supply) (code : Fin n → List Bool) (injective : Function.Injective code)
    (bounded : ∀ v, (code v).length ≤ labels) (row : BinaryWeightedPairRow (Fin n))
    (encoded : row.Encodes edges weight charges code costWidth amountWidth) :
    (binaryWordValue (steinerWeightedCapacityWord free ceiling supply row) : ℤ) =
      min (weightedNetworkCapacity edges ⟨free.toFinset,source,target⟩ weight charges supply row.arc) (supply : ℤ) ∧
      (steinerWeightedCapacityWord free ceiling supply row).length ≤ max ceiling.length supply := by
  have exact := binaryWeightedCapacityAtWithWork_spec edges weight charges positive free source target supply ceiling supplyWord
    code injective labels costWidth amountWidth bounded row encoded
  dsimp only at exact
  rw [steinerWeightedCapacityWord_binary free ceiling supply row code injective bounded encoded.1] at exact
  exact ⟨exact.1,exact.2.1⟩

private abbrev WeightedCapacitySymbol := SteinerAlignmentSymbol
private def weightedCapacityMark : WeightedCapacitySymbol := Sum.inr (false,false)
private abbrev weightedCapacityWord := encodeSteinerAlignmentWord
private def weightedCapacityQuery {n : ℕ} (free : List (Fin n × Fin n)) (arc : Fin n × Fin n) : SteinerUnaryArcQuery :=
  (steinerUnaryArcValues arc,free.map steinerUnaryArcValues)

private def weightedCapacityPaid (paid : Option (List Bool × BinaryWeightedLoad)) (supply : ℕ) : List WeightedCapacitySymbol :=
  match paid with
  | none => encodeSteinerBinaryCeilingDivisionLoop [] [] [] [] 0
  | some (cost,state) => encodeSteinerBinaryCeilingDivisionLoop state.amount cost [] [] supply

/-- Keep the attachment query and the free word before the binary paid request. -/
def encodeSteinerUnaryWeightedCapacityCell {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) : List WeightedCapacitySymbol :=
  (encodeSteinerUnaryArcQuery (weightedCapacityQuery free row.arc)).map Sum.inl++weightedCapacityMark::
    (weightedCapacityWord ceiling++weightedCapacityMark::weightedCapacityPaid row.paid supply)

def steinerUnaryWeightedCapacityCellAnswer {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) : List WeightedCapacitySymbol :=
  weightedCapacityWord (steinerWeightedCapacityWord free ceiling supply row)

private abbrev WeightedCapacityQuery := steinerUnaryArcQueryMachine
private abbrev WeightedCapacityDivide := steinerBinaryCeilingDivisionLoopMachine
private instance : Fintype WeightedCapacityQuery.Λ := WeightedCapacityQuery.ΛFin
private instance : Fintype WeightedCapacityQuery.σ := WeightedCapacityQuery.σFin
private instance : Fintype WeightedCapacityDivide.Λ := WeightedCapacityDivide.ΛFin
private instance : Fintype WeightedCapacityDivide.σ := WeightedCapacityDivide.σFin

private inductive WeightedCapacityField where
  | query | ceiling
  deriving DecidableEq

private instance : Fintype WeightedCapacityField where
  elems := {.query,.ceiling}
  complete := by intro p; cases p <;> simp

private inductive WeightedCapacityMove where
  | feedQuery | dropPaid | feedCeiling | dropCeiling | parkPaid | feedPaid
  deriving DecidableEq

private instance : Fintype WeightedCapacityMove where
  elems := {.feedQuery,.dropPaid,.feedCeiling,.dropCeiling,.parkPaid,.feedPaid}
  complete := by intro p; cases p <;> simp

private inductive WeightedCapacityLabel where
  | read (field : WeightedCapacityField) | move (part : WeightedCapacityMove) | inspect | done
  | query (label : WeightedCapacityQuery.Λ) | paid (label : WeightedCapacityDivide.Λ)
  deriving Fintype

private inductive WeightedCapacityPort where
  | child | answer | input | query | ceiling
  deriving DecidableEq

private def weightedCapacitySlot : WeightedCapacityPort → Fin 17
  | .child => 0
  | .answer => 13
  | .input => 14
  | .query => 15
  | .ceiling => 16

private abbrev WeightedCapacityRegister := Option WeightedCapacitySymbol × WeightedCapacityQuery.σ × WeightedCapacityDivide.σ
private abbrev WeightedCapacityCode := StackMachineTag.Program (Fin 17) WeightedCapacitySymbol WeightedCapacityLabel WeightedCapacityRegister

private def weightedCapacityInitial : WeightedCapacityRegister := (none,WeightedCapacityQuery.initialState,WeightedCapacityDivide.initialState)
private def weightedCapacityNext (label : WeightedCapacityLabel) : WeightedCapacityCode :=
  load (fun _ => weightedCapacityInitial) (goto fun _ => label)
private def weightedCapacityStop : WeightedCapacityCode := load (fun _ => weightedCapacityInitial) halt
private def weightedCapacityPop (port : WeightedCapacityPort) (rest : WeightedCapacityCode) : WeightedCapacityCode :=
  pop (weightedCapacitySlot port) (fun _ s => (s,WeightedCapacityQuery.initialState,WeightedCapacityDivide.initialState)) rest
private def weightedCapacityKeep (ports : List WeightedCapacityPort) (rest : WeightedCapacityCode) : WeightedCapacityCode :=
  ports.foldr (fun port code => push (weightedCapacitySlot port) (fun r => r.1.getD weightedCapacityMark) code) rest

private def weightedCapacityStartQuery : WeightedCapacityLabel := .query WeightedCapacityQuery.main
private def weightedCapacityStartDivide : WeightedCapacityLabel := .paid WeightedCapacityDivide.main

private def weightedCapacityFieldPort : WeightedCapacityField → WeightedCapacityPort
  | .query => .query
  | .ceiling => .ceiling

private def weightedCapacityAfterField : WeightedCapacityField → WeightedCapacityLabel
  | .query => .read .ceiling
  | .ceiling => .move .feedQuery

private def weightedCapacitySource : WeightedCapacityMove → WeightedCapacityPort
  | .feedQuery | .feedPaid => .query
  | .dropPaid | .parkPaid => .input
  | .feedCeiling | .dropCeiling => .ceiling

private def weightedCapacityDestination : WeightedCapacityMove → List WeightedCapacityPort
  | .feedQuery | .feedPaid => [.child]
  | .dropPaid | .dropCeiling => []
  | .feedCeiling => [.answer]
  | .parkPaid => [.query]

private def weightedCapacityAfter : WeightedCapacityMove → Option WeightedCapacityLabel
  | .feedQuery => some weightedCapacityStartQuery
  | .dropPaid => some (.move .feedCeiling)
  | .feedCeiling => none
  | .dropCeiling => some (.move .parkPaid)
  | .parkPaid => some (.move .feedPaid)
  | .feedPaid => some weightedCapacityStartDivide

private def weightedCapacityQueryTag :
    StackMachineTag (Option Bool) WeightedCapacitySymbol WeightedCapacityQuery.Λ WeightedCapacityLabel
      WeightedCapacityQuery.σ WeightedCapacityRegister where
  writeSymbol := Sum.inl
  readSymbol
    | .inl symbol => some symbol
    | .inr _ => none
  writeRegister r := (none,r,WeightedCapacityDivide.initialState)
  readRegister r := r.2.1
  writeLabel := .query
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def weightedCapacityDivideTag :
    StackMachineTag WeightedCapacitySymbol WeightedCapacitySymbol WeightedCapacityDivide.Λ WeightedCapacityLabel
      WeightedCapacityDivide.σ WeightedCapacityRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,WeightedCapacityQuery.initialState,r)
  readRegister r := r.2.2
  writeLabel := .paid
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def weightedCapacitySlots {k : ℕ} (fits : k ≤ 17) : Fin k ↪ Fin 17 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 17 → ℕ) same)

private def weightedCapacityQuerySlots : Fin 4 ↪ Fin 17 := weightedCapacitySlots (by decide)
private def weightedCapacityDivideSlots : Fin 14 ↪ Fin 17 := weightedCapacitySlots (by decide)

private def weightedCapacityProgram : WeightedCapacityLabel → WeightedCapacityCode
  | .read field => weightedCapacityPop .input <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some weightedCapacityMark)) (weightedCapacityNext (weightedCapacityAfterField field))
          (weightedCapacityKeep [weightedCapacityFieldPort field] (weightedCapacityNext (.read field))))
        weightedCapacityStop
  | .move part => weightedCapacityPop (weightedCapacitySource part) <|
      branch (fun r => r.1.isSome) (weightedCapacityKeep (weightedCapacityDestination part) (weightedCapacityNext (.move part)))
        ((weightedCapacityAfter part).elim weightedCapacityStop weightedCapacityNext)
  | .inspect => weightedCapacityPop .child <| branch (fun r => decide (r.1 = some (Sum.inl (some true))))
      (weightedCapacityNext (.move .dropPaid)) (weightedCapacityNext (.move .dropCeiling))
  | .done => weightedCapacityStop
  | .query label => StackIndexEmbedding.statement weightedCapacityQuerySlots
      (weightedCapacityQueryTag.returningStatement .inspect (WeightedCapacityQuery.m label))
  | .paid label => StackIndexEmbedding.statement weightedCapacityDivideSlots
      (weightedCapacityDivideTag.returningStatement .done (WeightedCapacityDivide.m label))

/-- Check free attachment membership before selecting the original ceiling or the capped quotient. -/
abbrev steinerUnaryWeightedCapacityCellMachine : FinTM2 where
  K := Fin 17
  k₀ := 14
  k₁ := 13
  Γ _ := WeightedCapacitySymbol
  Λ := WeightedCapacityLabel
  main := .read .query
  σ := WeightedCapacityRegister
  initialState := weightedCapacityInitial
  m := weightedCapacityProgram

@[ext]
private structure WeightedCapacityWords where
  child : List WeightedCapacitySymbol := []
  answer : List WeightedCapacitySymbol := []
  input : List WeightedCapacitySymbol := []
  query : List WeightedCapacitySymbol := []
  ceiling : List WeightedCapacitySymbol := []

private def weightedCapacityGet (words : WeightedCapacityWords) : WeightedCapacityPort → List WeightedCapacitySymbol
  | .child => words.child
  | .answer => words.answer
  | .input => words.input
  | .query => words.query
  | .ceiling => words.ceiling

private def weightedCapacityPut (words : WeightedCapacityWords) (port : WeightedCapacityPort)
    (data : List WeightedCapacitySymbol) : WeightedCapacityWords :=
  match port with
  | .child => {words with child := data}
  | .answer => {words with answer := data}
  | .input => {words with input := data}
  | .query => {words with query := data}
  | .ceiling => {words with ceiling := data}

private def weightedCapacityTapes (words : WeightedCapacityWords) (i : Fin 17) : List WeightedCapacitySymbol :=
  if i = 0 then words.child else if i = 13 then words.answer else if i = 14 then words.input
  else if i = 15 then words.query else if i = 16 then words.ceiling else []

private def weightedCapacityCfg (label : Option WeightedCapacityLabel) (words : WeightedCapacityWords) : steinerUnaryWeightedCapacityCellMachine.Cfg :=
  ⟨label,weightedCapacityInitial,weightedCapacityTapes words⟩

private abbrev WeightedCapacityRun (a b : steinerUnaryWeightedCapacityCellMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedCapacityCellMachine.step a (some b) time

private def weightedCapacityOne {a b : steinerUnaryWeightedCapacityCellMachine.Cfg}
    (step : steinerUnaryWeightedCapacityCellMachine.step a = some b) : WeightedCapacityRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def weightedCapacityThen {a b c : steinerUnaryWeightedCapacityCellMachine.Cfg} {x y : ℕ}
    (first : WeightedCapacityRun a b x) (second : WeightedCapacityRun b c y) : WeightedCapacityRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def weightedCapacityWithin {a b : steinerUnaryWeightedCapacityCellMachine.Cfg} {x y : ℕ}
    (run : WeightedCapacityRun a b x) (fits : x ≤ y) : WeightedCapacityRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem weightedCapacityTapeRead (words : WeightedCapacityWords) (port : WeightedCapacityPort) :
    weightedCapacityTapes words (weightedCapacitySlot port) = weightedCapacityGet words port := by
  cases port <;> rfl

private theorem weightedCapacityTapeWrite (words : WeightedCapacityWords) (port : WeightedCapacityPort) (data : List WeightedCapacitySymbol) :
    Function.update (weightedCapacityTapes words) (weightedCapacitySlot port) data =
      weightedCapacityTapes (weightedCapacityPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem weightedCapacityGetPut (words : WeightedCapacityWords) (port read : WeightedCapacityPort) (data : List WeightedCapacitySymbol) :
    weightedCapacityGet (weightedCapacityPut words port data) read = if read = port then data else weightedCapacityGet words read := by
  cases port <;> cases read <;> rfl

private theorem weightedCapacityPutPut (words : WeightedCapacityWords) (port : WeightedCapacityPort)
    (first second : List WeightedCapacitySymbol) :
    weightedCapacityPut (weightedCapacityPut words port first) port second = weightedCapacityPut words port second := by
  cases port <;> rfl

private theorem weightedCapacityWordsEq {a b : WeightedCapacityWords} (equal : ∀ port, weightedCapacityGet a port = weightedCapacityGet b port) :
    a = b :=
  WeightedCapacityWords.ext
    (equal .child) (equal .answer) (equal .input) (equal .query) (equal .ceiling)

private def weightedCapacityPrepend (ports : List WeightedCapacityPort) (data : List WeightedCapacitySymbol)
    (words : WeightedCapacityWords) : WeightedCapacityWords :=
  ports.foldl (fun ws port => weightedCapacityPut ws port (data++weightedCapacityGet ws port)) words

private theorem weightedCapacityPrependRead (ports : List WeightedCapacityPort) (unique : ports.Nodup)
    (data : List WeightedCapacitySymbol) (words : WeightedCapacityWords) (port : WeightedCapacityPort) :
    weightedCapacityGet (weightedCapacityPrepend ports data words) port =
      if port ∈ ports then data++weightedCapacityGet words port else weightedCapacityGet words port := by
  induction ports generalizing words with
  | nil => simp [weightedCapacityPrepend]
  | cons first rest ih =>
    let next := weightedCapacityPut words first (data++weightedCapacityGet words first)
    have separate := List.nodup_cons.mp unique
    change weightedCapacityGet (weightedCapacityPrepend rest data next) port =
      if port ∈ first::rest then data++weightedCapacityGet words port else weightedCapacityGet words port
    rw [ih separate.2,weightedCapacityGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem weightedCapacityPrependEmpty (ports : List WeightedCapacityPort) (unique : ports.Nodup) (words : WeightedCapacityWords) :
    weightedCapacityPrepend ports [] words = words := by
  apply weightedCapacityWordsEq
  intro port
  simp only [weightedCapacityPrependRead ports unique,List.nil_append,ite_self]

private theorem weightedCapacityPrependAppend (ports : List WeightedCapacityPort) (unique : ports.Nodup)
    (first second : List WeightedCapacitySymbol) (words : WeightedCapacityWords) :
    weightedCapacityPrepend ports first (weightedCapacityPrepend ports second words) = weightedCapacityPrepend ports (first++second) words := by
  apply weightedCapacityWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [weightedCapacityPrependRead ports unique,present,List.append_assoc]

private theorem weightedCapacityPrependWrite (ports : List WeightedCapacityPort) (unique : ports.Nodup)
    (part : WeightedCapacityPort) (apart : part ∉ ports) (prefixWord data : List WeightedCapacitySymbol) (words : WeightedCapacityWords) :
    weightedCapacityPrepend ports prefixWord (weightedCapacityPut words part data) =
      weightedCapacityPut (weightedCapacityPrepend ports prefixWord words) part data := by
  apply weightedCapacityWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [weightedCapacityPrependRead ports unique,weightedCapacityGetPut,apart]
  · simp [weightedCapacityPrependRead ports unique,weightedCapacityGetPut,same]

private theorem weightedCapacityKeepStepAux (ports : List WeightedCapacityPort) (symbol : WeightedCapacitySymbol)
    (rest : WeightedCapacityCode) (words : WeightedCapacityWords) :
    TM2.stepAux (weightedCapacityKeep ports rest)
        (some symbol,WeightedCapacityQuery.initialState,WeightedCapacityDivide.initialState)
        (weightedCapacityTapes words) =
      TM2.stepAux rest
        (some symbol,WeightedCapacityQuery.initialState,WeightedCapacityDivide.initialState)
        (weightedCapacityTapes (weightedCapacityPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (weightedCapacityKeep ports rest) _ (Function.update (weightedCapacityTapes words) (weightedCapacitySlot port)
        (symbol::weightedCapacityTapes words (weightedCapacitySlot port))) = _
    rw [weightedCapacityTapeRead,weightedCapacityTapeWrite]
    exact ih _

private theorem weightedCapacityMoveUnique (part : WeightedCapacityMove) : (weightedCapacityDestination part).Nodup := by
  cases part <;> decide +revert

private theorem weightedCapacityMoveApart (part : WeightedCapacityMove) : weightedCapacitySource part ∉ weightedCapacityDestination part := by
  cases part <;> decide +revert

private theorem weightedCapacityMoveOne (part : WeightedCapacityMove) (symbol : WeightedCapacitySymbol) (tail : List WeightedCapacitySymbol)
    (words : WeightedCapacityWords) :
    steinerUnaryWeightedCapacityCellMachine.step
      (weightedCapacityCfg (some (.move part)) (weightedCapacityPut words (weightedCapacitySource part) (symbol::tail))) =
      some (weightedCapacityCfg (some (.move part))
        (weightedCapacityPut (weightedCapacityPrepend (weightedCapacityDestination part) [symbol] words) (weightedCapacitySource part) tail)) := by
  change some (TM2.stepAux (weightedCapacityProgram (.move part)) weightedCapacityInitial
    (weightedCapacityTapes (weightedCapacityPut words (weightedCapacitySource part) (symbol::tail)))) = _
  simp only [weightedCapacityProgram,weightedCapacityPop,TM2.stepAux,weightedCapacityTapeRead,weightedCapacityGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,weightedCapacityTapeWrite,weightedCapacityPutPut]
  rw [weightedCapacityKeepStepAux,weightedCapacityPrependWrite _ (weightedCapacityMoveUnique part) _ (weightedCapacityMoveApart part)]
  rfl

private theorem weightedCapacityMoveLast (part : WeightedCapacityMove) (words : WeightedCapacityWords) :
    steinerUnaryWeightedCapacityCellMachine.step
      (weightedCapacityCfg (some (.move part)) (weightedCapacityPut words (weightedCapacitySource part) [])) =
      some (weightedCapacityCfg (weightedCapacityAfter part) (weightedCapacityPut words (weightedCapacitySource part) [])) := by
  change some (TM2.stepAux (weightedCapacityProgram (.move part)) weightedCapacityInitial
    (weightedCapacityTapes (weightedCapacityPut words (weightedCapacitySource part) []))) = _
  simp only [weightedCapacityProgram,weightedCapacityPop,TM2.stepAux,weightedCapacityTapeRead,weightedCapacityGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,weightedCapacityTapeWrite,weightedCapacityPutPut]
  cases weightedCapacityAfter part <;> rfl

private def weightedCapacityMove (part : WeightedCapacityMove) (word : List WeightedCapacitySymbol) (words : WeightedCapacityWords) :
    WeightedCapacityRun (weightedCapacityCfg (some (.move part)) (weightedCapacityPut words (weightedCapacitySource part) word))
      (weightedCapacityCfg (weightedCapacityAfter part) (weightedCapacityPut
        (weightedCapacityPrepend (weightedCapacityDestination part) word.reverse words) (weightedCapacitySource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,weightedCapacityPrependEmpty _ (weightedCapacityMoveUnique part)]
    exact weightedCapacityOne (weightedCapacityMoveLast part words)
  | cons symbol word ih =>
    have first := weightedCapacityOne (weightedCapacityMoveOne part symbol word words)
    have all := weightedCapacityThen first (ih (weightedCapacityPrepend (weightedCapacityDestination part) [symbol] words))
    rw [weightedCapacityPrependAppend _ (weightedCapacityMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem weightedCapacityInit (word : List WeightedCapacitySymbol) :
    initList steinerUnaryWeightedCapacityCellMachine word = weightedCapacityCfg (some (.read .query)) {input := word} := by
  apply congrArg (fun stk : Fin 17 → List WeightedCapacitySymbol =>
    (⟨some (.read .query),weightedCapacityInitial,stk⟩ : steinerUnaryWeightedCapacityCellMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem weightedCapacityHalt (word : List WeightedCapacitySymbol) :
    haltList steinerUnaryWeightedCapacityCellMachine word = weightedCapacityCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 17 → List WeightedCapacitySymbol =>
    (⟨none,weightedCapacityInitial,stk⟩ : steinerUnaryWeightedCapacityCellMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem weightedCapacityFieldApart (field : WeightedCapacityField) : .input ∉ [weightedCapacityFieldPort field] := by
  cases field <;> decide +revert

private theorem weightedCapacityScanOne (field : WeightedCapacityField) (symbol : WeightedCapacitySymbol) (tail : List WeightedCapacitySymbol)
    (words : WeightedCapacityWords) (different : symbol ≠ weightedCapacityMark) :
    steinerUnaryWeightedCapacityCellMachine.step
      (weightedCapacityCfg (some (.read field)) {words with input := symbol::tail}) =
      some (weightedCapacityCfg (some (.read field))
        {weightedCapacityPrepend [weightedCapacityFieldPort field] [symbol] words with input := tail}) := by
  change some (TM2.stepAux (weightedCapacityProgram (.read field)) weightedCapacityInitial
    (weightedCapacityTapes {words with input := symbol::tail})) = _
  simp only [weightedCapacityProgram,weightedCapacityPop,TM2.stepAux,weightedCapacityTapeRead,weightedCapacityGet,weightedCapacityTapeWrite,
    weightedCapacityPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.some.injEq,different,
    decide_false,Bool.cond_false]
  rw [weightedCapacityKeepStepAux]
  change some (TM2.stepAux (weightedCapacityNext (.read field)) _ (weightedCapacityTapes
    (weightedCapacityPrepend [weightedCapacityFieldPort field] [symbol] (weightedCapacityPut words .input tail)))) = _
  rw [weightedCapacityPrependWrite _ (by simp) _ (weightedCapacityFieldApart field)]
  rfl

private theorem weightedCapacityScanEnd (field : WeightedCapacityField) (tail : List WeightedCapacitySymbol) (words : WeightedCapacityWords) :
    steinerUnaryWeightedCapacityCellMachine.step
      (weightedCapacityCfg (some (.read field)) {words with input := weightedCapacityMark::tail}) =
      some (weightedCapacityCfg (some (weightedCapacityAfterField field)) {words with input := tail}) := by
  change some (⟨some (weightedCapacityAfterField field),weightedCapacityInitial,Function.update
    (weightedCapacityTapes {words with input := weightedCapacityMark::tail}) (weightedCapacitySlot .input) tail⟩ :
      steinerUnaryWeightedCapacityCellMachine.Cfg) = _
  rw [weightedCapacityTapeWrite]
  rfl

private def weightedCapacityScan (field : WeightedCapacityField) (word tail : List WeightedCapacitySymbol) (words : WeightedCapacityWords)
    (safe : ∀ s ∈ word, s ≠ weightedCapacityMark) :
    WeightedCapacityRun (weightedCapacityCfg (some (.read field)) {words with input := word++weightedCapacityMark::tail})
      (weightedCapacityCfg (some (weightedCapacityAfterField field))
        {weightedCapacityPrepend [weightedCapacityFieldPort field] word.reverse words with input := tail}) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,weightedCapacityPrependEmpty _ (by simp)]
    exact weightedCapacityOne (weightedCapacityScanEnd field tail words)
  | cons symbol word ih =>
    have first := weightedCapacityOne (weightedCapacityScanOne field symbol (word++weightedCapacityMark::tail) words
      (safe symbol List.mem_cons_self))
    have later := ih (weightedCapacityPrepend [weightedCapacityFieldPort field] [symbol] words)
      (fun s present => safe s (List.mem_cons_of_mem _ present))
    have run := weightedCapacityThen first later
    rw [weightedCapacityPrependAppend _ (by simp)] at run
    simpa only [List.reverse_cons,List.cons_append,List.length_cons,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using run

private theorem weightedCapacitySafe (word : List (Option Bool)) :
    ∀ s ∈ word.map (Sum.inl : Option Bool → WeightedCapacitySymbol), s ≠ weightedCapacityMark := by
  intro s present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private def weightedCapacityPrepare (request : List (Option Bool)) (ceiling : List Bool) (paid : List WeightedCapacitySymbol) :
    let Q := request.map (Sum.inl : Option Bool → WeightedCapacitySymbol)
    let C := weightedCapacityWord ceiling
    WeightedCapacityRun (initList steinerUnaryWeightedCapacityCellMachine (Q++weightedCapacityMark::(C++weightedCapacityMark::paid)))
      (weightedCapacityCfg (some weightedCapacityStartQuery) {child := Q,input := paid,ceiling := C.reverse})
      (2*Q.length+C.length+3) := by
  let Q := request.map (Sum.inl : Option Bool → WeightedCapacitySymbol)
  let C := weightedCapacityWord ceiling
  have wordSafe : ∀ s ∈ C, s ≠ weightedCapacityMark := by
    change ∀ s ∈ ceiling.map (Sum.inl ∘ some), s ≠ weightedCapacityMark
    rw [← List.map_map]
    exact weightedCapacitySafe _
  have queryRun := weightedCapacityScan .query Q (C++weightedCapacityMark::paid) {} (weightedCapacitySafe request)
  have ceilingRun := weightedCapacityScan .ceiling C paid {query := Q.reverse} wordSafe
  have restore := weightedCapacityMove .feedQuery Q.reverse {input := paid,ceiling := C.reverse}
  simp only [weightedCapacityFieldPort,weightedCapacityAfterField,weightedCapacitySource,weightedCapacityDestination,
    weightedCapacityAfter,weightedCapacityPrepend,weightedCapacityGet,weightedCapacityPut,List.foldl_cons,List.foldl_nil,
    List.append_nil,List.reverse_reverse,List.length_reverse] at queryRun ceilingRun restore
  change WeightedCapacityRun (initList steinerUnaryWeightedCapacityCellMachine
    (Q++weightedCapacityMark::(C++weightedCapacityMark::paid)))
    (weightedCapacityCfg (some weightedCapacityStartQuery) {child := Q,input := paid,ceiling := C.reverse}) (2*Q.length+C.length+3)
  rw [weightedCapacityInit]
  apply weightedCapacityWithin (weightedCapacityThen (weightedCapacityThen queryRun ceilingRun) restore)
  omega

private theorem weightedCapacityUnused (paid ceiling : List WeightedCapacitySymbol) (i : Fin 17) (below : i.val < 14) :
    weightedCapacityTapes {input := paid,ceiling := ceiling} i = [] := by
  have apart (j : Fin 17) (above : 14 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [weightedCapacityTapes,apart 14 (by decide),apart 16 (by decide)]

private theorem weightedCapacityBoundary {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 17) (below : ∀ i, (slot i).val < 14)
    (tag : StackMachineTag A WeightedCapacitySymbol L WeightedCapacityLabel R WeightedCapacityRegister)
    (returnTo label : WeightedCapacityLabel) (paid ceiling : List WeightedCapacitySymbol)
    (port : Fin k) (hostPort : WeightedCapacityPort) (agrees : slot port = weightedCapacitySlot hostPort)
    (data : List A) (cfg : TM2.Cfg (fun _ : Fin k => A) L R) (atLabel : (tag.returningConfiguration returnTo cfg).l = some label)
    (atRegister : tag.writeRegister cfg.var = weightedCapacityInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then data else []) :
    StackIndexEmbedding.mountedReturn slot tag returnTo (weightedCapacityTapes {input := paid,ceiling := ceiling}) cfg =
      weightedCapacityCfg (some label) (weightedCapacityPut {input := paid,ceiling := ceiling} hostPort
        (data.map tag.writeSymbol)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton slot tag returnTo _
    (fun i => weightedCapacityUnused paid ceiling _ (below i)) cfg port data label _ atLabel atRegister atTapes,
    agrees,weightedCapacityTapeWrite]
  rfl

private noncomputable def weightedCapacityRunQuery (paid ceiling : List WeightedCapacitySymbol)
    {input output : List (Option Bool)} {time : ℕ} (run : TM2OutputsInTime WeightedCapacityQuery input (some output) time) :
    WeightedCapacityRun (weightedCapacityCfg (some weightedCapacityStartQuery)
      {child := input.map Sum.inl,input := paid,ceiling := ceiling})
      (weightedCapacityCfg (some .inspect) {child := output.map Sum.inl,input := paid,ceiling := ceiling}) time := by
  have below (i : Fin 4) : (weightedCapacityQuerySlots i).val < 14 := i.isLt.trans_le (by decide)
  have first := weightedCapacityBoundary weightedCapacityQuerySlots below weightedCapacityQueryTag .inspect weightedCapacityStartQuery
    paid ceiling 0 .child rfl input (initList WeightedCapacityQuery input) rfl rfl (fun _ => rfl)
  have last := weightedCapacityBoundary weightedCapacityQuerySlots below weightedCapacityQueryTag .inspect .inspect
    paid ceiling 0 .child rfl output (haltList WeightedCapacityQuery output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run weightedCapacityQuerySlots weightedCapacityQueryTag .inspect
    (weightedCapacityTapes {input := paid,ceiling := ceiling}) (base := WeightedCapacityQuery.m) (host := weightedCapacityProgram)
    (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private theorem weightedCapacityInspect (pass : Bool) (paid ceiling : List WeightedCapacitySymbol) :
    steinerUnaryWeightedCapacityCellMachine.step (weightedCapacityCfg (some .inspect) {
        child := [Sum.inl (some pass)]
        input := paid
        ceiling := ceiling }) =
      some (weightedCapacityCfg (some (.move (if pass then .dropPaid else .dropCeiling))) {input := paid,ceiling := ceiling}) := by
  cases pass <;> (
    change some (⟨some (.move _),weightedCapacityInitial,Function.update
      (weightedCapacityTapes {child := [_],input := paid,ceiling := ceiling}) (weightedCapacitySlot .child) []⟩ :
        steinerUnaryWeightedCapacityCellMachine.Cfg) = _
    rw [weightedCapacityTapeWrite]
    rfl)

private def weightedCapacityReturnCeiling (paid ceiling : List WeightedCapacitySymbol) :
    WeightedCapacityRun (weightedCapacityCfg (some (.move .dropPaid)) {input := paid,ceiling := ceiling.reverse})
      (haltList steinerUnaryWeightedCapacityCellMachine ceiling) (paid.length+ceiling.length+2) := by
  have drop := weightedCapacityMove .dropPaid paid {ceiling := ceiling.reverse}
  have take := weightedCapacityMove .feedCeiling ceiling.reverse {}
  simp only [weightedCapacitySource,weightedCapacityDestination,weightedCapacityAfter,weightedCapacityPrepend,
    weightedCapacityPut,weightedCapacityGet,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,
    List.length_reverse] at drop take
  rw [weightedCapacityHalt]
  apply weightedCapacityWithin (weightedCapacityThen drop take)
  omega

private def weightedCapacityPrepareDivide (paid ceiling : List WeightedCapacitySymbol) :
    WeightedCapacityRun (weightedCapacityCfg (some (.move .dropCeiling)) {input := paid,ceiling := ceiling.reverse})
      (weightedCapacityCfg (some weightedCapacityStartDivide) {child := paid}) (ceiling.length+2*paid.length+3) := by
  have discard := weightedCapacityMove .dropCeiling ceiling.reverse {input := paid}
  have park := weightedCapacityMove .parkPaid paid {}
  have restore := weightedCapacityMove .feedPaid paid.reverse {}
  simp only [weightedCapacitySource,weightedCapacityDestination,weightedCapacityAfter,weightedCapacityPrepend,weightedCapacityPut,
    weightedCapacityGet,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at discard park restore
  apply weightedCapacityWithin (weightedCapacityThen (weightedCapacityThen discard park) restore)
  omega

private noncomputable def weightedCapacityRunDivide {input output : List WeightedCapacitySymbol} {time : ℕ}
    (run : TM2OutputsInTime WeightedCapacityDivide input (some output) time) :
    WeightedCapacityRun (weightedCapacityCfg (some weightedCapacityStartDivide) {child := input})
      (haltList steinerUnaryWeightedCapacityCellMachine output) (time+1) := by
  have below (i : Fin 14) : (weightedCapacityDivideSlots i).val < 14 := i.isLt
  have first := weightedCapacityBoundary weightedCapacityDivideSlots below weightedCapacityDivideTag .done weightedCapacityStartDivide
    [] [] 0 .child rfl input (initList WeightedCapacityDivide input) rfl rfl (fun _ => rfl)
  have last := weightedCapacityBoundary weightedCapacityDivideSlots below weightedCapacityDivideTag .done .done
    [] [] 13 .answer rfl output (haltList WeightedCapacityDivide output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run weightedCapacityDivideSlots weightedCapacityDivideTag .done
    (weightedCapacityTapes {}) (base := WeightedCapacityDivide.m) (host := weightedCapacityProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  have direct : WeightedCapacityRun (weightedCapacityCfg (some weightedCapacityStartDivide) {child := input})
      (weightedCapacityCfg (some .done) {answer := output}) time := by
    have inWord : input.map weightedCapacityDivideTag.writeSymbol = input := List.map_id _
    have outWord : output.map weightedCapacityDivideTag.writeSymbol = output := List.map_id _
    rw [inWord,outWord] at lifted
    exact lifted
  have finish : WeightedCapacityRun (weightedCapacityCfg (some .done) {answer := output})
      (haltList steinerUnaryWeightedCapacityCellMachine output) 1 := by
    rw [weightedCapacityHalt]
    exact weightedCapacityOne rfl
  exact weightedCapacityThen direct finish

private def weightedCapacityPaidResult (paid : Option (List Bool × BinaryWeightedLoad)) (supply : ℕ) : List WeightedCapacitySymbol :=
  match paid with
  | none => []
  | some (cost,state) => weightedCapacityWord (binaryClippedWeightedCapacityWithWork cost state supply).1

private noncomputable def weightedCapacityPaidRun (paid : Option (List Bool × BinaryWeightedLoad)) (supply : ℕ) :
    let input := weightedCapacityPaid paid supply
    TM2OutputsInTime WeightedCapacityDivide input (some (weightedCapacityPaidResult paid supply))
      (steinerBinaryCeilingDivisionLoopTime input.length) := by
  cases paid with
  | none => exact steinerBinaryCeilingDivisionLoopMachine_run [] [] [] [] 0
  | some pair =>
    rcases pair with ⟨cost,state⟩
    exact steinerBinaryCeilingDivisionLoopMachine_run state.amount cost [] [] supply

private theorem weightedCapacityClockMono : Monotone steinerBinaryCeilingDivisionLoopTime := by
  intro x y le
  unfold steinerBinaryCeilingDivisionLoopTime
  dsimp only
  gcongr

/-- The unary membership query and any paid capacity call fit the original frame length. -/
def steinerUnaryWeightedCapacityCellTime (size : ℕ) : ℕ :=
  steinerBinaryCeilingDivisionLoopTime size+5*size

/-- Run the exact free-attachment test and return the correct capacity word. -/
noncomputable def steinerUnaryWeightedCapacityCellMachine_run {n : ℕ} (free : List (Fin n × Fin n))
    (ceiling : List Bool) (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    let input := encodeSteinerUnaryWeightedCapacityCell free ceiling supply row
    TM2OutputsInTime steinerUnaryWeightedCapacityCellMachine input
      (some (steinerUnaryWeightedCapacityCellAnswer free ceiling supply row)) (steinerUnaryWeightedCapacityCellTime input.length) := by
  let Q := weightedCapacityQuery free row.arc
  let A := encodeSteinerUnaryArcQuery Q
  let K := A.map (Sum.inl : Option Bool → WeightedCapacitySymbol)
  let C := weightedCapacityWord ceiling
  let P := weightedCapacityPaid row.paid supply
  let X := (encodeSteinerUnaryWeightedCapacityCell free ceiling supply row).length
  have headerSize : X = K.length+C.length+P.length+2 := by
    change (K++weightedCapacityMark::(C++weightedCapacityMark::P)).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have querySize : K.length = A.length := List.length_map _
  have member : Q.1 ∈ Q.2 ↔ row.arc ∈ free := by
    change steinerUnaryArcValues row.arc ∈ free.map steinerUnaryArcValues ↔ row.arc ∈ free
    rw [steinerUnaryArcValues_mem_finset,List.mem_toFinset]
  have flag : steinerUnaryArcQueryAnswer Q = [some (decide (row.arc ∈ free))] := by
    rw [steinerUnaryArcQueryAnswer,show decide (Q.1 ∈ Q.2) = decide (row.arc ∈ free) from decide_eq_decide.mpr member]
  have setup := weightedCapacityPrepare A ceiling P
  have found := weightedCapacityRunQuery P C.reverse (steinerUnaryArcQueryMachine_run Q)
  rw [flag] at found
  have openQuery := weightedCapacityThen setup found
  by_cases attach : row.arc ∈ free
  · rw [decide_eq_true attach] at openQuery
    have pick := weightedCapacityOne (weightedCapacityInspect true P C.reverse)
    have ceilingRun := weightedCapacityReturnCeiling P C
    have run := weightedCapacityThen (weightedCapacityThen openQuery pick) ceilingRun
    have exactOutput : steinerUnaryWeightedCapacityCellAnswer free ceiling supply row = C := by
      simp only [steinerUnaryWeightedCapacityCellAnswer,steinerWeightedCapacityWord,attach,ite_true,C]
    dsimp only
    rw [exactOutput]
    apply weightedCapacityWithin run
    change 2*K.length+C.length+3+(3*A.length+1)+1+(P.length+C.length+2) ≤ steinerBinaryCeilingDivisionLoopTime X+5*X
    omega
  · rw [decide_eq_false attach] at openQuery
    have pick := weightedCapacityOne (weightedCapacityInspect false P C.reverse)
    have feed := weightedCapacityPrepareDivide P C
    have paid := weightedCapacityRunDivide (weightedCapacityPaidRun row.paid supply)
    have run := weightedCapacityThen (weightedCapacityThen (weightedCapacityThen openQuery pick) feed) paid
    have exactOutput : steinerUnaryWeightedCapacityCellAnswer free ceiling supply row = weightedCapacityPaidResult row.paid supply := by
      simp only [steinerUnaryWeightedCapacityCellAnswer,steinerWeightedCapacityWord,attach,ite_false]
      cases row.paid <;> rfl
    have budget := weightedCapacityClockMono (show P.length ≤ X by omega)
    dsimp only
    rw [exactOutput]
    apply weightedCapacityWithin run
    change 2*K.length+C.length+3+(3*A.length+1)+1+(C.length+2*P.length+3)+
      (steinerBinaryCeilingDivisionLoopTime P.length+1) ≤ steinerBinaryCeilingDivisionLoopTime X+5*X
    omega

/-- Each weighted pair capacity has one native polynomial in its framed query length. -/
noncomputable def steinerUnaryWeightedCapacityCellMachine_polytime :
    TM2ComputableInPolyTime
      (fun req : Σ n : ℕ, List (Fin n × Fin n) × List Bool × ℕ × BinaryWeightedPairRow (Fin n) =>
        match req with
        | ⟨_,free,ceiling,supply,row⟩ => encodeSteinerUnaryWeightedCapacityCell free ceiling supply row)
      id (fun req => match req with
        | ⟨_,free,ceiling,supply,row⟩ => steinerUnaryWeightedCapacityCellAnswer free ceiling supply row) where
  tm := steinerUnaryWeightedCapacityCellMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let x : Polynomial ℕ := Polynomial.X
    x+(x+Polynomial.C 1)*(Polynomial.C 26*(x+x*(x+Polynomial.C 2))+Polynomial.C 12)+Polynomial.C 5*x
  outputsFun req := by
    rcases req with ⟨n,free,ceiling,supply,row⟩
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryWeightedCapacityCellTime,steinerBinaryCeilingDivisionLoopTime] using
      steinerUnaryWeightedCapacityCellMachine_run free ceiling supply row

end OnlineReachabilityPreservers
