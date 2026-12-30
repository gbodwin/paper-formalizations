import OnlineReachabilityPreservers.SteinerUnaryBoundedSeparatorMachine
import OnlineReachabilityPreservers.SteinerUnaryWeightedCapacityCellMachine

/-! Return one weighted capacity record in the signed separator's row format. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev WeightedRowSymbol := SteinerGraphSeedStartSymbol
private def weightedRowMark : WeightedRowSymbol := Sum.inl ()
private def weightedRowSign : WeightedRowSymbol := steinerGraphSeedWordSymbol (some false)
private def weightedRowEnd : WeightedRowSymbol := steinerGraphSeedWordSymbol none
private def weightedRowDigits (word : List Bool) : List WeightedRowSymbol := word.map (steinerGraphSeedWordSymbol ∘ some)
private def weightedRowWrite : SteinerAlignmentSymbol → WeightedRowSymbol
  | .inl word => steinerGraphSeedWordSymbol word
  | .inr (false,bit) => Sum.inr (Sum.inl bit)
  | .inr (true,bit) => Sum.inr (Sum.inr (Sum.inl bit))

private def weightedRowRead : WeightedRowSymbol → Option SteinerAlignmentSymbol
  | Sum.inl () => none
  | Sum.inr (Sum.inl bit) => some (.inr (false,bit))
  | Sum.inr (Sum.inr (Sum.inl bit)) => some (.inr (true,bit))
  | Sum.inr (Sum.inr (Sum.inr word)) => some (.inl word)

private theorem weightedRowReadWrite (symbol : SteinerAlignmentSymbol) : weightedRowRead (weightedRowWrite symbol) = some symbol := by
  cases symbol with
  | inl bit => rfl
  | inr pair => rcases pair with ⟨tag,bit⟩; cases tag <;> rfl

/-- Save the original endpoints before running their weighted capacity request. -/
def encodeSteinerUnaryWeightedCapacityRow {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) : List WeightedRowSymbol :=
  encodeSteinerUnaryCutRowStream [row.arc]++weightedRowMark::
    (encodeSteinerUnaryWeightedCapacityCell free ceiling supply row).map weightedRowWrite

/-- A signed capacity row contains zero initial flow and the exact original unary key. -/
def steinerUnaryWeightedCapacityRowAnswer {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) : List WeightedRowSymbol :=
  weightedRowSign::weightedRowEnd::(weightedRowDigits (steinerWeightedCapacityWord free ceiling supply row)++
    weightedRowMark::encodeSteinerUnaryCutRowStream [row.arc])

/-- Capacities retain the exact original row order with one zero flow per key. -/
def steinerWeightedCapacitySignedRows {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ)
    (rows : List (BinaryWeightedPairRow (Fin n))) : List (BinaryCapacityFlowRow (Fin n × Fin n)) :=
  steinerZeroFlowRows (rows.map (fun row => (row.arc,steinerWeightedCapacityWord free ceiling supply row)))

/-- The complete ordered table agrees with the metered capacities initialized at zero flow. -/
theorem steinerWeightedCapacitySignedRows_binary {n labels : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) (code : Fin n → List Bool) (injective : Function.Injective code)
    (bounded : ∀ v, (code v).length ≤ labels)
    (matching : ∀ row ∈ rows, row.labels = (code row.arc.1,code row.arc.2)) :
    (zeroBinaryFlowRowsWithWork (binaryWeightedCapacityRowsWithWork (binaryEncodeArcs code free) ceiling supply rows).1).1 =
      binaryEncodeCapacityFlowRows code (steinerWeightedCapacitySignedRows free ceiling supply rows) := by
  have ordered : (binaryWeightedCapacityRowsWithWork (binaryEncodeArcs code free) ceiling supply rows).1 =
      binaryEncodeCapacityRows code (rows.map (fun row => (row.arc,steinerWeightedCapacityWord free ceiling supply row))) := by
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      have head := steinerWeightedCapacityWord_binary free ceiling supply row code injective bounded (matching row List.mem_cons_self)
      have tail := ih (fun item present => matching item (List.mem_cons_of_mem _ present))
      change (row.labels,(binaryWeightedCapacityAtWithWork (binaryEncodeArcs code free) ceiling supply row).1)::
        (binaryWeightedCapacityRowsWithWork (binaryEncodeArcs code free) ceiling supply rest).1 = _
      rw [head,tail,matching row List.mem_cons_self]
      rfl
  rw [ordered]
  exact steinerZeroFlowRows_binary _ code

private theorem weightedRowArcKey {n : ℕ} (arc : Fin n × Fin n) :
    encodeSteinerUnaryCutRowStream [arc] =
      (List.replicate arc.1.val (steinerGraphSeedWordSymbol (some true))++[weightedRowEnd])++
        (List.replicate arc.2.val (steinerGraphSeedWordSymbol (some true))++[weightedRowEnd]) := by
  change (encodeSteinerUnaryArcRows [(arc.1.val,arc.2.val)]).map steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_cons]
  simp only [encodeSteinerUnaryArcRows,List.flatMap_nil,List.map_append,List.map_cons,List.map_replicate,weightedRowEnd,
    List.append_assoc,List.cons_append,List.nil_append]
  rfl

/-- Concatenated capacity records are the exact input for the signed residual network. -/
theorem steinerUnaryWeightedCapacityRowAnswer_signed {n : ℕ} (free : List (Fin n × Fin n))
    (ceiling : List Bool) (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    encodeSteinerUnaryResidualGraph (steinerWeightedCapacitySignedRows free ceiling supply rows) =
      encodeSteinerUnaryResidualGraph (n := n) []++rows.flatMap (steinerUnaryWeightedCapacityRowAnswer free ceiling supply) := by
  let header := List.replicate n (steinerGraphSeedWordSymbol (some true))++[weightedRowEnd]
  have empty : encodeSteinerUnaryResidualGraph (n := n) [] = header := by
    change header++[] = header
    exact List.append_nil _
  rw [empty]
  change header++_ = header++_
  congr 1
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    let word := steinerWeightedCapacityWord free ceiling supply row
    let a := List.replicate row.arc.1.val (steinerGraphSeedWordSymbol (some true))++[weightedRowEnd]
    let b := List.replicate row.arc.2.val (steinerGraphSeedWordSymbol (some true))++[weightedRowEnd]
    change (((encodeSteinerBinaryResidualTest ⟨false,[]⟩ word).map steinerGraphSeedWordSymbol)++
      weightedRowMark::(a++b))++_ =
      steinerUnaryWeightedCapacityRowAnswer free ceiling supply row++rows.flatMap (steinerUnaryWeightedCapacityRowAnswer free ceiling supply)
    refine (congrArg (fun rest => (((encodeSteinerBinaryResidualTest ⟨false,[]⟩ word).map steinerGraphSeedWordSymbol)++
      weightedRowMark::(a++b))++rest) ih).trans ?_
    rw [steinerUnaryWeightedCapacityRowAnswer,weightedRowArcKey]
    simp only [encodeSteinerBinaryResidualTest,encodeSteinerBinaryComparison,List.map_nil,List.nil_append,List.map_cons,
      List.map_map,List.cons_append,weightedRowDigits,weightedRowSign,weightedRowEnd,word,a,b]

private theorem weightedRowCountLength (amount divisor count multiple : List Bool) (fuel : ℕ) :
    (binaryCeilingDivLoopWithWork amount divisor fuel count multiple).1.length ≤ count.length+fuel := by
  induction fuel generalizing count multiple with
  | zero => simp [binaryCeilingDivLoopWithWork]
  | succ fuel ih =>
    let next := steinerBinaryCeilingDivisionStep amount divisor count multiple
    have length : next.2.1.length ≤ count.length+1 := (steinerBinaryCeilingDivisionStep_length amount divisor count multiple).1
    have shape :
        (binaryCeilingDivLoopWithWork amount divisor (fuel+1) count multiple).1 =
          if next.1 then (binaryCeilingDivLoopWithWork amount divisor fuel next.2.1 next.2.2).1 else next.2.1 :=
      steinerBinaryCeilingDivisionStep_metered amount divisor count multiple fuel
    rw [shape]
    split
    · exact (ih next.2.1 next.2.2).trans (by omega)
    · omega

/-- The native capacity result fits inside the original weighted query, including raw inputs. -/
theorem steinerUnaryWeightedCapacityCellAnswer_length_le {n : ℕ} (free : List (Fin n × Fin n))
    (ceiling : List Bool) (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    (steinerUnaryWeightedCapacityCellAnswer free ceiling supply row).length ≤
      (encodeSteinerUnaryWeightedCapacityCell free ceiling supply row).length := by
  unfold steinerUnaryWeightedCapacityCellAnswer steinerWeightedCapacityWord encodeSteinerUnaryWeightedCapacityCell
  by_cases attach : row.arc ∈ free
  · simp only [attach,ite_true,encodeSteinerAlignmentWord,List.length_map,List.length_append,List.length_cons]
    omega
  · simp only [attach,ite_false]
    cases paid : row.paid with
    | none => simp [encodeSteinerAlignmentWord]
    | some pair =>
      rcases pair with ⟨cost,state⟩
      have width : (binaryClippedWeightedCapacityWithWork cost state supply).1.length ≤ supply := by
        simp only [binaryClippedWeightedCapacityWithWork]
        simpa only [List.length_nil,Nat.zero_add] using weightedRowCountLength state.amount cost [] [] supply
      let B := encodeSteinerBinaryCeilingDivisionLoop state.amount cost [] [] supply
      have capacity : supply ≤ B.length := by
        simp only [B,encodeSteinerBinaryCeilingDivisionLoop,List.length_append,List.length_cons,List.length_replicate]
        omega
      change (encodeSteinerAlignmentWord (binaryClippedWeightedCapacityWithWork cost state supply).1).length ≤
        (_++Sum.inr (false,false)::(encodeSteinerAlignmentWord ceiling++Sum.inr (false,false)::B)).length
      simp only [encodeSteinerAlignmentWord,List.length_map,List.length_append,List.length_cons]
      omega

private abbrev WeightedRowCell := steinerUnaryWeightedCapacityCellMachine
private instance : Fintype WeightedRowCell.Λ := WeightedRowCell.ΛFin
private instance : Fintype WeightedRowCell.σ := WeightedRowCell.σFin

private inductive WeightedRowMove where
  | restoreKey | parkWord | restoreWord
  deriving DecidableEq

private instance : Fintype WeightedRowMove where
  elems := {.restoreKey,.parkWord,.restoreWord}
  complete := by intro p; cases p <;> simp

private inductive WeightedRowLabel where
  | key | move (part : WeightedRowMove) | mark | finish | cell (label : WeightedRowCell.Λ)
  deriving Fintype

private inductive WeightedRowPort where
  | input | word | archive | answer
  deriving DecidableEq

private def weightedRowSlot : WeightedRowPort → Fin 19
  | .input => 14
  | .word => 13
  | .archive => 17
  | .answer => 18

private abbrev WeightedRowRegister := Option WeightedRowSymbol × WeightedRowCell.σ
private abbrev WeightedRowCode := StackMachineTag.Program (Fin 19) WeightedRowSymbol WeightedRowLabel WeightedRowRegister

private def weightedRowInitial : WeightedRowRegister := (none,WeightedRowCell.initialState)
private def weightedRowNext (label : WeightedRowLabel) : WeightedRowCode :=
  load (fun _ => weightedRowInitial) (goto fun _ => label)
private def weightedRowStop : WeightedRowCode := load (fun _ => weightedRowInitial) halt
private def weightedRowPop (port : WeightedRowPort) (rest : WeightedRowCode) : WeightedRowCode :=
  pop (weightedRowSlot port) (fun _ s => (s,WeightedRowCell.initialState)) rest
private def weightedRowKeep (ports : List WeightedRowPort) (rest : WeightedRowCode) : WeightedRowCode :=
  ports.foldr (fun port code => push (weightedRowSlot port) (fun r => r.1.getD weightedRowMark) code) rest

private def weightedRowStart : WeightedRowLabel := .cell WeightedRowCell.main

private def weightedRowSource : WeightedRowMove → WeightedRowPort
  | .restoreKey | .restoreWord => .archive
  | .parkWord => .word

private def weightedRowDestination : WeightedRowMove → List WeightedRowPort
  | .restoreKey | .restoreWord => [.answer]
  | .parkWord => [.archive]

private def weightedRowAfter : WeightedRowMove → Option WeightedRowLabel
  | .restoreKey => some .mark
  | .parkWord => some (.move .restoreWord)
  | .restoreWord => some .finish

private def weightedRowTag :
    StackMachineTag SteinerAlignmentSymbol WeightedRowSymbol WeightedRowCell.Λ WeightedRowLabel WeightedRowCell.σ WeightedRowRegister where
  writeSymbol := weightedRowWrite
  readSymbol := weightedRowRead
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .cell
  read_written_symbol := weightedRowReadWrite
  read_written_register _ := rfl

private def weightedRowSlots : Fin 17 ↪ Fin 19 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 19 → ℕ) same)

private def weightedRowProgram : WeightedRowLabel → WeightedRowCode
  | .key => weightedRowPop .input <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some weightedRowMark)) (weightedRowNext weightedRowStart)
          (weightedRowKeep [.archive] (weightedRowNext .key)))
        weightedRowStop
  | .move part => weightedRowPop (weightedRowSource part) <|
      branch (fun r => r.1.isSome) (weightedRowKeep (weightedRowDestination part) (weightedRowNext (.move part)))
        ((weightedRowAfter part).elim weightedRowStop weightedRowNext)
  | .mark => push (weightedRowSlot .answer) (fun _ => weightedRowMark) (weightedRowNext (.move .parkWord))
  | .finish => push (weightedRowSlot .answer) (fun _ => weightedRowEnd) <|
      push (weightedRowSlot .answer) (fun _ => weightedRowSign) weightedRowStop
  | .cell label => StackIndexEmbedding.statement weightedRowSlots
      (weightedRowTag.returningStatement (.move .restoreKey) (WeightedRowCell.m label))

/-- Preserve the key while computing and emitting the signed zero-flow row. -/
abbrev steinerUnaryWeightedCapacityRowMachine : FinTM2 where
  K := Fin 19
  k₀ := 14
  k₁ := 18
  Γ _ := WeightedRowSymbol
  Λ := WeightedRowLabel
  main := .key
  σ := WeightedRowRegister
  initialState := weightedRowInitial
  m := weightedRowProgram

@[ext]
private structure WeightedRowWords where
  input : List WeightedRowSymbol := []
  word : List WeightedRowSymbol := []
  archive : List WeightedRowSymbol := []
  answer : List WeightedRowSymbol := []

private def weightedRowGet (words : WeightedRowWords) : WeightedRowPort → List WeightedRowSymbol
  | .input => words.input
  | .word => words.word
  | .archive => words.archive
  | .answer => words.answer

private def weightedRowPut (words : WeightedRowWords) (port : WeightedRowPort) (data : List WeightedRowSymbol) : WeightedRowWords :=
  match port with
  | .input => {words with input := data}
  | .word => {words with word := data}
  | .archive => {words with archive := data}
  | .answer => {words with answer := data}

private def weightedRowTapes (words : WeightedRowWords) (i : Fin 19) : List WeightedRowSymbol :=
  if i = 14 then words.input else if i = 13 then words.word else if i = 17 then words.archive
  else if i = 18 then words.answer else []

private def weightedRowCfg (label : Option WeightedRowLabel) (words : WeightedRowWords) : steinerUnaryWeightedCapacityRowMachine.Cfg :=
  ⟨label,weightedRowInitial,weightedRowTapes words⟩

private abbrev WeightedRowRun (a b : steinerUnaryWeightedCapacityRowMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedCapacityRowMachine.step a (some b) time

private def weightedRowOne {a b : steinerUnaryWeightedCapacityRowMachine.Cfg}
    (step : steinerUnaryWeightedCapacityRowMachine.step a = some b) : WeightedRowRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def weightedRowThen {a b c : steinerUnaryWeightedCapacityRowMachine.Cfg} {x y : ℕ}
    (first : WeightedRowRun a b x) (second : WeightedRowRun b c y) : WeightedRowRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def weightedRowWithin {a b : steinerUnaryWeightedCapacityRowMachine.Cfg} {x y : ℕ}
    (run : WeightedRowRun a b x) (fits : x ≤ y) : WeightedRowRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem weightedRowTapeRead (words : WeightedRowWords) (port : WeightedRowPort) :
    weightedRowTapes words (weightedRowSlot port) = weightedRowGet words port := by
  cases port <;> rfl

private theorem weightedRowTapeWrite (words : WeightedRowWords) (port : WeightedRowPort) (data : List WeightedRowSymbol) :
    Function.update (weightedRowTapes words) (weightedRowSlot port) data =
      weightedRowTapes (weightedRowPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem weightedRowGetPut (words : WeightedRowWords) (port read : WeightedRowPort) (data : List WeightedRowSymbol) :
    weightedRowGet (weightedRowPut words port data) read = if read = port then data else weightedRowGet words read := by
  cases port <;> cases read <;> rfl

private theorem weightedRowPutPut (words : WeightedRowWords) (port : WeightedRowPort)
    (first second : List WeightedRowSymbol) :
    weightedRowPut (weightedRowPut words port first) port second = weightedRowPut words port second := by
  cases port <;> rfl

private theorem weightedRowWordsEq {a b : WeightedRowWords} (equal : ∀ port, weightedRowGet a port = weightedRowGet b port) :
    a = b :=
  WeightedRowWords.ext
    (equal .input) (equal .word) (equal .archive) (equal .answer)

private def weightedRowPrepend (ports : List WeightedRowPort) (data : List WeightedRowSymbol)
    (words : WeightedRowWords) : WeightedRowWords :=
  ports.foldl (fun ws port => weightedRowPut ws port (data++weightedRowGet ws port)) words

private theorem weightedRowPrependRead (ports : List WeightedRowPort) (unique : ports.Nodup)
    (data : List WeightedRowSymbol) (words : WeightedRowWords) (port : WeightedRowPort) :
    weightedRowGet (weightedRowPrepend ports data words) port =
      if port ∈ ports then data++weightedRowGet words port else weightedRowGet words port := by
  induction ports generalizing words with
  | nil => simp [weightedRowPrepend]
  | cons first rest ih =>
    let next := weightedRowPut words first (data++weightedRowGet words first)
    have separate := List.nodup_cons.mp unique
    change weightedRowGet (weightedRowPrepend rest data next) port =
      if port ∈ first::rest then data++weightedRowGet words port else weightedRowGet words port
    rw [ih separate.2,weightedRowGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem weightedRowPrependEmpty (ports : List WeightedRowPort) (unique : ports.Nodup) (words : WeightedRowWords) :
    weightedRowPrepend ports [] words = words := by
  apply weightedRowWordsEq
  intro port
  simp only [weightedRowPrependRead ports unique,List.nil_append,ite_self]

private theorem weightedRowPrependAppend (ports : List WeightedRowPort) (unique : ports.Nodup)
    (first second : List WeightedRowSymbol) (words : WeightedRowWords) :
    weightedRowPrepend ports first (weightedRowPrepend ports second words) = weightedRowPrepend ports (first++second) words := by
  apply weightedRowWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [weightedRowPrependRead ports unique,present,List.append_assoc]

private theorem weightedRowPrependWrite (ports : List WeightedRowPort) (unique : ports.Nodup)
    (part : WeightedRowPort) (apart : part ∉ ports) (prefixWord data : List WeightedRowSymbol) (words : WeightedRowWords) :
    weightedRowPrepend ports prefixWord (weightedRowPut words part data) =
      weightedRowPut (weightedRowPrepend ports prefixWord words) part data := by
  apply weightedRowWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [weightedRowPrependRead ports unique,weightedRowGetPut,apart]
  · simp [weightedRowPrependRead ports unique,weightedRowGetPut,same]

private theorem weightedRowKeepStepAux (ports : List WeightedRowPort) (symbol : WeightedRowSymbol)
    (rest : WeightedRowCode) (words : WeightedRowWords) :
    TM2.stepAux (weightedRowKeep ports rest)
        (some symbol,WeightedRowCell.initialState)
        (weightedRowTapes words) =
      TM2.stepAux rest
        (some symbol,WeightedRowCell.initialState)
        (weightedRowTapes (weightedRowPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (weightedRowKeep ports rest) _ (Function.update (weightedRowTapes words) (weightedRowSlot port)
        (symbol::weightedRowTapes words (weightedRowSlot port))) = _
    rw [weightedRowTapeRead,weightedRowTapeWrite]
    exact ih _

private theorem weightedRowMoveUnique (part : WeightedRowMove) : (weightedRowDestination part).Nodup := by
  cases part <;> decide +revert

private theorem weightedRowMoveApart (part : WeightedRowMove) : weightedRowSource part ∉ weightedRowDestination part := by
  cases part <;> decide +revert

private theorem weightedRowMoveOne (part : WeightedRowMove) (symbol : WeightedRowSymbol) (tail : List WeightedRowSymbol)
    (words : WeightedRowWords) :
    steinerUnaryWeightedCapacityRowMachine.step
      (weightedRowCfg (some (.move part)) (weightedRowPut words (weightedRowSource part) (symbol::tail))) =
      some (weightedRowCfg (some (.move part))
        (weightedRowPut (weightedRowPrepend (weightedRowDestination part) [symbol] words) (weightedRowSource part) tail)) := by
  change some (TM2.stepAux (weightedRowProgram (.move part)) weightedRowInitial
    (weightedRowTapes (weightedRowPut words (weightedRowSource part) (symbol::tail)))) = _
  simp only [weightedRowProgram,weightedRowPop,TM2.stepAux,weightedRowTapeRead,weightedRowGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,weightedRowTapeWrite,weightedRowPutPut]
  rw [weightedRowKeepStepAux,weightedRowPrependWrite _ (weightedRowMoveUnique part) _ (weightedRowMoveApart part)]
  rfl

private theorem weightedRowMoveLast (part : WeightedRowMove) (words : WeightedRowWords) :
    steinerUnaryWeightedCapacityRowMachine.step
      (weightedRowCfg (some (.move part)) (weightedRowPut words (weightedRowSource part) [])) =
      some (weightedRowCfg (weightedRowAfter part) (weightedRowPut words (weightedRowSource part) [])) := by
  change some (TM2.stepAux (weightedRowProgram (.move part)) weightedRowInitial
    (weightedRowTapes (weightedRowPut words (weightedRowSource part) []))) = _
  simp only [weightedRowProgram,weightedRowPop,TM2.stepAux,weightedRowTapeRead,weightedRowGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,weightedRowTapeWrite,weightedRowPutPut]
  cases weightedRowAfter part <;> rfl

private def weightedRowMove (part : WeightedRowMove) (word : List WeightedRowSymbol) (words : WeightedRowWords) :
    WeightedRowRun (weightedRowCfg (some (.move part)) (weightedRowPut words (weightedRowSource part) word))
      (weightedRowCfg (weightedRowAfter part) (weightedRowPut
        (weightedRowPrepend (weightedRowDestination part) word.reverse words) (weightedRowSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,weightedRowPrependEmpty _ (weightedRowMoveUnique part)]
    exact weightedRowOne (weightedRowMoveLast part words)
  | cons symbol word ih =>
    have first := weightedRowOne (weightedRowMoveOne part symbol word words)
    have all := weightedRowThen first (ih (weightedRowPrepend (weightedRowDestination part) [symbol] words))
    rw [weightedRowPrependAppend _ (weightedRowMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem weightedRowInit (word : List WeightedRowSymbol) :
    initList steinerUnaryWeightedCapacityRowMachine word = weightedRowCfg (some .key) {input := word} := by
  apply congrArg (fun stk : Fin 19 → List WeightedRowSymbol =>
    (⟨some .key,weightedRowInitial,stk⟩ : steinerUnaryWeightedCapacityRowMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem weightedRowHalt (word : List WeightedRowSymbol) :
    haltList steinerUnaryWeightedCapacityRowMachine word = weightedRowCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 19 → List WeightedRowSymbol =>
    (⟨none,weightedRowInitial,stk⟩ : steinerUnaryWeightedCapacityRowMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem weightedRowReadOne (symbol : WeightedRowSymbol) (tail : List WeightedRowSymbol)
    (words : WeightedRowWords) (different : symbol ≠ weightedRowMark) :
    steinerUnaryWeightedCapacityRowMachine.step (weightedRowCfg (some .key) {words with input := symbol::tail}) =
      some (weightedRowCfg (some .key) {words with input := tail,archive := symbol::words.archive}) := by
  change some (TM2.stepAux (weightedRowProgram .key) weightedRowInitial
    (weightedRowTapes {words with input := symbol::tail})) = _
  simp only [weightedRowProgram,weightedRowPop,TM2.stepAux,weightedRowTapeRead,weightedRowGet,weightedRowTapeWrite,
    weightedRowPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.some.injEq,different,
    decide_false,Bool.cond_false]
  rw [weightedRowKeepStepAux]
  rfl

private theorem weightedRowEndPrefix (remaining : List WeightedRowSymbol) (words : WeightedRowWords) :
    steinerUnaryWeightedCapacityRowMachine.step (weightedRowCfg (some .key) {words with input := weightedRowMark::remaining}) =
      some (weightedRowCfg (some weightedRowStart) {words with input := remaining}) := by
  change some (⟨some weightedRowStart,weightedRowInitial,Function.update
    (weightedRowTapes {words with input := weightedRowMark::remaining}) (weightedRowSlot .input) remaining⟩ :
    steinerUnaryWeightedCapacityRowMachine.Cfg) = _
  rw [weightedRowTapeWrite]
  rfl

private def weightedRowScan (keys remaining : List WeightedRowSymbol) (words : WeightedRowWords)
    (safe : ∀ s ∈ keys, s ≠ weightedRowMark) :
    WeightedRowRun (weightedRowCfg (some .key) {words with input := keys++weightedRowMark::remaining})
      (weightedRowCfg (some weightedRowStart) {words with input := remaining,archive := keys.reverse++words.archive})
      (keys.length+1) := by
  induction keys generalizing words with
  | nil => exact weightedRowOne (weightedRowEndPrefix remaining words)
  | cons symbol keys ih =>
    have first := weightedRowOne (weightedRowReadOne symbol (keys++weightedRowMark::remaining) words
      (safe symbol List.mem_cons_self))
    have rest := ih {words with archive := symbol::words.archive}
      (fun s present => safe s (List.mem_cons_of_mem _ present))
    have both := weightedRowThen first rest
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    apply weightedRowWithin both
    omega

private def weightedRowPrepare (keys rounding : List WeightedRowSymbol) (safe : ∀ s ∈ keys, s ≠ weightedRowMark) :
    WeightedRowRun (initList steinerUnaryWeightedCapacityRowMachine (keys++weightedRowMark::rounding))
      (weightedRowCfg (some weightedRowStart) {archive := keys.reverse,input := rounding}) (keys.length+1) := by
  rw [weightedRowInit]
  simpa only [List.append_nil] using weightedRowScan keys rounding {} safe

private theorem weightedRowKeySafe {n : ℕ} (arc : Fin n × Fin n) :
    ∀ symbol ∈ encodeSteinerUnaryCutRowStream [arc], symbol ≠ weightedRowMark := by
  intro symbol present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private theorem weightedRowUnused (key : List WeightedRowSymbol) (i : Fin 19) (below : i.val < 17) :
    weightedRowTapes {archive := key.reverse} i = [] := by
  have apart : i ≠ (17 : Fin 19) := by
    intro same
    rw [same] at below
    omega
  simp [weightedRowTapes,apart]

private theorem weightedRowBoundary (key : List WeightedRowSymbol) (port : Fin 17) (hostPort : WeightedRowPort)
    (agrees : weightedRowSlots port = weightedRowSlot hostPort) (data : List SteinerAlignmentSymbol)
    (cfg : WeightedRowCell.Cfg) (label : WeightedRowLabel)
    (atLabel : (weightedRowTag.returningConfiguration (.move .restoreKey) cfg).l = some label)
    (atRegister : weightedRowTag.writeRegister cfg.var = weightedRowInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then data else []) :
    StackIndexEmbedding.mountedReturn weightedRowSlots weightedRowTag (.move .restoreKey)
        (weightedRowTapes {archive := key.reverse}) cfg =
      weightedRowCfg (some label) (weightedRowPut {archive := key.reverse} hostPort (data.map weightedRowWrite)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton weightedRowSlots weightedRowTag (.move .restoreKey) _
    (fun i => weightedRowUnused key _ i.isLt) cfg port data label _ atLabel atRegister atTapes,agrees,weightedRowTapeWrite]
  rfl

private noncomputable def weightedRowRunChild (key : List WeightedRowSymbol)
    {input output : List SteinerAlignmentSymbol} {time : ℕ} (run : TM2OutputsInTime WeightedRowCell input (some output) time) :
    WeightedRowRun (weightedRowCfg (some weightedRowStart) {input := input.map weightedRowWrite,archive := key.reverse})
      (weightedRowCfg (some (.move .restoreKey)) {word := output.map weightedRowWrite,archive := key.reverse}) time := by
  have first := weightedRowBoundary key 14 .input rfl input (initList WeightedRowCell input) weightedRowStart rfl rfl (fun _ => rfl)
  have last := weightedRowBoundary key 13 .word rfl output (haltList WeightedRowCell output)
    (.move .restoreKey) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run weightedRowSlots weightedRowTag (.move .restoreKey)
    (weightedRowTapes {archive := key.reverse}) (base := WeightedRowCell.m) (host := weightedRowProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private theorem weightedRowReturnMark (key word : List WeightedRowSymbol) :
    steinerUnaryWeightedCapacityRowMachine.step (weightedRowCfg (some .mark) {word := word,answer := key}) =
      some (weightedRowCfg (some (.move .parkWord)) {word := word,answer := weightedRowMark::key}) := by
  change some (⟨some (.move .parkWord),weightedRowInitial,Function.update
    (weightedRowTapes {word := word,answer := key}) (weightedRowSlot .answer) (weightedRowMark::key)⟩ :
      steinerUnaryWeightedCapacityRowMachine.Cfg) = _
  rw [weightedRowTapeWrite]
  rfl

private theorem weightedRowReturnSign (data : List WeightedRowSymbol) :
    steinerUnaryWeightedCapacityRowMachine.step (weightedRowCfg (some .finish) {answer := data}) =
      some (weightedRowCfg none {answer := weightedRowSign::weightedRowEnd::data}) := by
  change some (⟨none,weightedRowInitial,Function.update
    (Function.update (weightedRowTapes {answer := data}) (weightedRowSlot .answer) (weightedRowEnd::data))
    (weightedRowSlot .answer) (weightedRowSign::weightedRowEnd::data)⟩ : steinerUnaryWeightedCapacityRowMachine.Cfg) = _
  rw [weightedRowTapeWrite,weightedRowTapeWrite]
  rfl

private def weightedRowFinish (key word : List WeightedRowSymbol) :
    WeightedRowRun (weightedRowCfg (some (.move .restoreKey)) {word := word,archive := key.reverse})
      (haltList steinerUnaryWeightedCapacityRowMachine (weightedRowSign::weightedRowEnd::(word++weightedRowMark::key)))
      (key.length+2*word.length+5) := by
  have copyKey := weightedRowMove .restoreKey key.reverse {word := word}
  have mark := weightedRowOne (weightedRowReturnMark key word)
  have save := weightedRowMove .parkWord word {answer := weightedRowMark::key}
  have copyWord := weightedRowMove .restoreWord word.reverse {answer := weightedRowMark::key}
  have sign := weightedRowOne (weightedRowReturnSign (word++weightedRowMark::key))
  simp only [weightedRowSource,weightedRowDestination,weightedRowAfter,weightedRowPut,weightedRowGet,weightedRowPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at copyKey save copyWord
  rw [weightedRowHalt]
  apply weightedRowWithin (weightedRowThen (weightedRowThen (weightedRowThen (weightedRowThen copyKey mark) save) copyWord) sign)
  omega

private theorem weightedRowClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b le
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

private theorem weightedRowCellDigits {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    (steinerUnaryWeightedCapacityCellAnswer free ceiling supply row).map weightedRowWrite =
      weightedRowDigits (steinerWeightedCapacityWord free ceiling supply row) := by
  simp only [steinerUnaryWeightedCapacityCellAnswer,encodeSteinerAlignmentWord,weightedRowDigits,List.map_map]
  rfl

/-- Signed row construction adds only the sign and two field delimiters around the native capacity and key. -/
theorem steinerUnaryWeightedCapacityRowAnswer_length_le {n : ℕ}
    (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    (steinerUnaryWeightedCapacityRowAnswer free ceiling supply row).length ≤
      (encodeSteinerUnaryWeightedCapacityRow free ceiling supply row).length+2 := by
  have width := steinerUnaryWeightedCapacityCellAnswer_length_le free ceiling supply row
  unfold steinerUnaryWeightedCapacityRowAnswer encodeSteinerUnaryWeightedCapacityRow
  rw [← weightedRowCellDigits free ceiling supply row]
  simp only [List.length_cons,List.length_map,List.length_append]
  omega

/-- The key archive and signed framing add linear overhead to weighted capacity selection. -/
noncomputable def steinerUnaryWeightedCapacityRowTime (size : ℕ) : ℕ :=
  steinerUnaryWeightedCapacityCellMachine_polytime.time.eval size+2*size+6

/-- Run one row and return the exact signed residual input, including the original key. -/
noncomputable def steinerUnaryWeightedCapacityRowMachine_run {n : ℕ} (free : List (Fin n × Fin n))
    (ceiling : List Bool) (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    let input := encodeSteinerUnaryWeightedCapacityRow free ceiling supply row
    TM2OutputsInTime steinerUnaryWeightedCapacityRowMachine input
      (some (steinerUnaryWeightedCapacityRowAnswer free ceiling supply row)) (steinerUnaryWeightedCapacityRowTime input.length) := by
  let K := encodeSteinerUnaryCutRowStream [row.arc]
  let I := encodeSteinerUnaryWeightedCapacityCell free ceiling supply row
  let O := steinerUnaryWeightedCapacityCellAnswer free ceiling supply row
  let P := O.map weightedRowWrite
  let X := (encodeSteinerUnaryWeightedCapacityRow free ceiling supply row).length
  let q := steinerUnaryWeightedCapacityCellMachine_polytime.time
  have frame : X = K.length+I.length+1 := by
    change (K++weightedRowMark::I.map weightedRowWrite).length = _
    simp only [List.length_append,List.length_cons,List.length_map]
    omega
  have width : O.length ≤ I.length := steinerUnaryWeightedCapacityCellAnswer_length_le free ceiling supply row
  have digits : P.length = O.length := List.length_map _
  have steps := weightedRowClockMono q (show I.length ≤ X by omega)
  change q.eval I.length ≤ q.eval X at steps
  have save := weightedRowPrepare K (I.map weightedRowWrite) (weightedRowKeySafe row.arc)
  have compute := steinerUnaryWeightedCapacityCellMachine_polytime.outputsFun ⟨n,free,ceiling,supply,row⟩
  change TM2OutputsInTime WeightedRowCell (I.map id) (some (O.map id)) (q.eval I.length) at compute
  simp only [List.map_id] at compute
  have child := weightedRowRunChild K compute
  have finish := weightedRowFinish K P
  have output : steinerUnaryWeightedCapacityRowAnswer free ceiling supply row =
      weightedRowSign::weightedRowEnd::(P++weightedRowMark::K) := by
    unfold steinerUnaryWeightedCapacityRowAnswer
    rw [← weightedRowCellDigits free ceiling supply row]
  dsimp only
  rw [output]
  apply weightedRowWithin (weightedRowThen (weightedRowThen save child) finish)
  change K.length+1+q.eval I.length+(K.length+2*P.length+5) ≤ q.eval X+2*X+6
  omega

/-- One polynomial bounds the exact weighted signed row on its supplied frame. -/
noncomputable def steinerUnaryWeightedCapacityRowMachine_polytime :
    TM2ComputableInPolyTime
      (fun inp : Σ n : ℕ, List (Fin n × Fin n) × List Bool × ℕ × BinaryWeightedPairRow (Fin n) =>
        match inp with
        | ⟨_,free,ceiling,supply,row⟩ => encodeSteinerUnaryWeightedCapacityRow free ceiling supply row)
      id (fun inp => match inp with
        | ⟨_,free,ceiling,supply,row⟩ => steinerUnaryWeightedCapacityRowAnswer free ceiling supply row) where
  tm := steinerUnaryWeightedCapacityRowMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryWeightedCapacityCellMachine_polytime.time+Polynomial.C 2*Polynomial.X+Polynomial.C 6
  outputsFun inp := by
    rcases inp with ⟨n,free,ceiling,supply,row⟩
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryWeightedCapacityRowTime] using steinerUnaryWeightedCapacityRowMachine_run free ceiling supply row

end OnlineReachabilityPreservers
