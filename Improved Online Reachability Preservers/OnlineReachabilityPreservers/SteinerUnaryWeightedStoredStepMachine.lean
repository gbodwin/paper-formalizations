import OnlineReachabilityPreservers.SteinerUnaryWeightedStoredSeparatorMachine
import OnlineReachabilityPreservers.SteinerBinaryWeightedLoopWork

/-! Run one weighted separation and charge its cut against the stored table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- A covered demand keeps its table. A reported cut advances the selected paid states. -/
def steinerWeightedStoredStepRows {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    Option (List (Fin n × Fin n)) × List (BinaryWeightedPairRow (Fin n)) :=
  let cut := steinerWeightedSeparatorRows arcs free ceiling rows source target supply
  (cut,cut.elim rows (fun chosen => steinerChargeWeightedStateRows chosen rows))

/-- One native stored-table step agrees with the metered loop restricted to one separation. -/
theorem steinerWeightedStoredStepRows_binary {n labels : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) (code : Fin n → List Bool)
    (injective : Function.Injective code) (bounded : ∀ v, (code v).length ≤ labels)
    (matching : ∀ row ∈ rows, row.labels = (code row.arc.1,code row.arc.2)) :
    let native := steinerWeightedStoredStepRows arcs free ceiling rows source target supply
    (binaryWeightedCoverLoopWithWork (binaryEncodeArcs code arcs) (binaryEncodeArcs code free) ceiling
      (code source) (code target) n supply 1 rows).1 = (native.2,native.1.toList.map (binaryEncodeArcs code)) := by
  unfold binaryWeightedCoverLoopWithWork steinerWeightedStoredStepRows
  dsimp only
  rw [steinerWeightedSeparatorRows_binary arcs free ceiling rows source target supply code injective bounded matching]
  cases cut : steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
  | none => rfl
  | some chosen =>
    change ((chargeBinaryWeightedPairRowsWithWork (binaryEncodeArcs code chosen) rows).1,[binaryEncodeArcs code chosen]) = _
    rw [steinerChargeWeightedStateRows_binary chosen rows code injective bounded matching]
    rfl

/-- An outer delimiter separates the fixed frame and table, and the returned report and table. -/
abbrev SteinerWeightedStoredStepSymbol := Unit ⊕ SteinerWeightedStoredSeparatorSymbol
private abbrev WeightedStepSymbol := SteinerWeightedStoredStepSymbol
private def weightedStepMark : WeightedStepSymbol := Sum.inl ()
private def weightedStepWrap (word : List SteinerWeightedStoredSeparatorSymbol) : List WeightedStepSymbol := word.map Sum.inr
private def weightedStepStateSymbol (symbol : SteinerAlignmentSymbol) : WeightedStepSymbol :=
  Sum.inr (Sum.inr (Sum.inr (steinerWeightedCapacityFrameSymbol symbol)))
/-- Store the current ordered weighted table in the step alphabet. -/
def steinerUnaryWeightedStoredStepTable {n : ℕ} (rows : List (BinaryWeightedPairRow (Fin n))) : List WeightedStepSymbol :=
  (encodeSteinerUnaryWeightedStateTable rows).map weightedStepStateSymbol
private def weightedStepTableMark : WeightedStepSymbol := weightedStepStateSymbol (Sum.inr (true,true))

/-- Keep one copy of the fixed weighted request and the current stored table. -/
def encodeSteinerUnaryWeightedStoredStep {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) : List SteinerWeightedStoredStepSymbol :=
  weightedStepWrap (encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling [] source target supply)++
    weightedStepMark::steinerUnaryWeightedStoredStepTable rows

/-- Appending the current table to the fixed empty-table frame gives the full step input. -/
theorem encodeSteinerUnaryWeightedStoredStep_append {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    encodeSteinerUnaryWeightedStoredStep arcs free ceiling rows source target supply =
      encodeSteinerUnaryWeightedStoredStep arcs free ceiling [] source target supply++steinerUnaryWeightedStoredStepTable rows := by
  let H := weightedStepWrap (encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling [] source target supply)
  let S := steinerUnaryWeightedStoredStepTable rows
  change H++weightedStepMark::S = (H++[weightedStepMark])++S
  simp only [List.append_assoc,List.singleton_append]

/-- Report the exact marked cut before the next table, with an outer boundary between them. -/
def steinerUnaryWeightedStoredStepAnswer {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) : List SteinerWeightedStoredStepSymbol :=
  weightedStepWrap (steinerUnaryWeightedStoredSeparatorAnswer arcs free ceiling rows source target supply)++
    weightedStepMark::steinerUnaryWeightedStoredStepTable (steinerWeightedStoredStepRows arcs free ceiling rows source target supply).2

private abbrev WeightedStepSeparator := steinerUnaryWeightedStoredSeparatorMachine
private abbrev WeightedStepUpdate := steinerUnaryWeightedStateTableMachine
private instance : Fintype WeightedStepSeparator.Λ := WeightedStepSeparator.ΛFin
private instance : Fintype WeightedStepSeparator.σ := WeightedStepSeparator.σFin
private instance : Fintype WeightedStepUpdate.Λ := WeightedStepUpdate.ΛFin
private instance : Fintype WeightedStepUpdate.σ := WeightedStepUpdate.σFin

private inductive WeightedStepMove where
  | copyStored | feedStored | feedFixed | collectCut | feedUnchanged | feedUpdate | feedCut
  | parkUpdated | feedUpdated | feedRecord
  deriving DecidableEq

private instance : Fintype WeightedStepMove where
  elems := {.copyStored,.feedStored,.feedFixed,.collectCut,.feedUnchanged,.feedUpdate,.feedCut,.parkUpdated,.feedUpdated,.feedRecord}
  complete := by intro part; cases part <;> simp

private inductive WeightedStepWrite where
  | table | report
  deriving DecidableEq

private instance : Fintype WeightedStepWrite where
  elems := {.table,.report}
  complete := by intro part; cases part <;> simp

private inductive WeightedStepLabel where
  | fixed | inspect | move (part : WeightedStepMove) | write (part : WeightedStepWrite)
  | separator (label : WeightedStepSeparator.Λ) | update (label : WeightedStepUpdate.Λ)
  deriving Fintype

private inductive WeightedStepPort where
  | cut | separation | update | updated | input | answer | fixed | stored | staged | cutSave | report
  deriving DecidableEq

private def weightedStepSlot : WeightedStepPort → Fin 59
  | .cut => 0
  | .separation => 11
  | .update => 13
  | .updated => 14
  | .input => 52
  | .answer => 53
  | .fixed => 54
  | .stored => 55
  | .staged => 56
  | .cutSave => 57
  | .report => 58

private abbrev WeightedStepRegister := Option WeightedStepSymbol × WeightedStepSeparator.σ × WeightedStepUpdate.σ
private abbrev WeightedStepCode := StackMachineTag.Program (Fin 59) WeightedStepSymbol WeightedStepLabel WeightedStepRegister

private def weightedStepInitial : WeightedStepRegister := (none,WeightedStepSeparator.initialState,WeightedStepUpdate.initialState)
private def weightedStepNext (label : WeightedStepLabel) : WeightedStepCode := load (fun _ => weightedStepInitial) (goto fun _ => label)
private def weightedStepStop : WeightedStepCode := load (fun _ => weightedStepInitial) halt
private def weightedStepPop (port : WeightedStepPort) (rest : WeightedStepCode) : WeightedStepCode :=
  pop (weightedStepSlot port) (fun _ s => (s,WeightedStepSeparator.initialState,WeightedStepUpdate.initialState)) rest
private def weightedStepKeep (ports : List WeightedStepPort) (rest : WeightedStepCode) : WeightedStepCode :=
  ports.foldr (fun port code => push (weightedStepSlot port) (fun r => r.1.getD weightedStepMark) code) rest

private def weightedStepSeparatorStart : WeightedStepLabel := .separator WeightedStepSeparator.main
private def weightedStepUpdateStart : WeightedStepLabel := .update WeightedStepUpdate.main

private def weightedStepSource : WeightedStepMove → WeightedStepPort
  | .copyStored => .input
  | .feedStored | .feedUpdated => .staged
  | .feedFixed => .fixed
  | .collectCut => .cut
  | .feedUnchanged | .feedUpdate => .stored
  | .feedCut => .cutSave
  | .parkUpdated => .updated
  | .feedRecord => .report

private def weightedStepDestination : WeightedStepMove → List WeightedStepPort
  | .copyStored => [.staged,.stored]
  | .feedStored | .feedFixed => [.separation]
  | .collectCut => [.cutSave,.report]
  | .feedUnchanged | .feedUpdated | .feedRecord => [.answer]
  | .feedUpdate | .feedCut => [.update]
  | .parkUpdated => [.staged]

private def weightedStepAfter : WeightedStepMove → Option WeightedStepLabel
  | .copyStored => some (.move .feedStored)
  | .feedStored => some (.move .feedFixed)
  | .feedFixed => some weightedStepSeparatorStart
  | .collectCut => some (.move .feedUpdate)
  | .feedUnchanged | .feedUpdated => some (.write .report)
  | .feedUpdate => some (.write .table)
  | .feedCut => some weightedStepUpdateStart
  | .parkUpdated => some (.move .feedUpdated)
  | .feedRecord => none

private def weightedStepWritePort : WeightedStepWrite → WeightedStepPort
  | .table => .update
  | .report => .answer

private def weightedStepWriteValue : WeightedStepWrite → WeightedStepSymbol
  | .table => weightedStepTableMark
  | .report => weightedStepMark

private def weightedStepWriteNext : WeightedStepWrite → WeightedStepLabel
  | .table => .move .feedCut
  | .report => .move .feedRecord

private def weightedStepSeparatorTag :
    StackMachineTag SteinerWeightedStoredSeparatorSymbol WeightedStepSymbol WeightedStepSeparator.Λ WeightedStepLabel
      WeightedStepSeparator.σ WeightedStepRegister where
  writeSymbol := Sum.inr
  readSymbol
    | .inl () => none
    | .inr word => some word
  writeRegister r := (none,r,WeightedStepUpdate.initialState)
  readRegister r := r.2.1
  writeLabel := .separator
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def weightedStepUpdateTag :
    StackMachineTag SteinerAlignmentSymbol WeightedStepSymbol WeightedStepUpdate.Λ WeightedStepLabel
      WeightedStepUpdate.σ WeightedStepRegister where
  writeSymbol := weightedStepStateSymbol
  readSymbol
    | .inr (.inr (.inr graph)) => steinerWeightedCapacityFrameAlignment graph
    | _ => none
  writeRegister r := (none,WeightedStepSeparator.initialState,r)
  readRegister r := r.2.2
  writeLabel := .update
  read_written_symbol := steinerWeightedCapacityFrameAlignment_symbol
  read_written_register _ := rfl

private def weightedStepSlots {k : ℕ} (fits : k ≤ 59) : Fin k ↪ Fin 59 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 59 → ℕ) same)

private def weightedStepSeparatorSlots : Fin 52 ↪ Fin 59 := weightedStepSlots (by decide)
private def weightedStepUpdateSlots : Fin 20 ↪ Fin 59 := weightedStepSlots (by decide)

private def weightedStepIsMark : Option WeightedStepSymbol → Bool
  | some (.inl ()) => true
  | _ => false

private def weightedStepProgram : WeightedStepLabel → WeightedStepCode
  | .fixed => weightedStepPop .input <|
      branch (fun r => r.1.isSome)
        (branch (fun r => weightedStepIsMark r.1) (weightedStepNext (.move .copyStored))
          (weightedStepKeep [.fixed] (weightedStepNext .fixed)))
        weightedStepStop
  | .inspect => weightedStepPop .cut <|
      branch (fun r => r.1.isSome) (weightedStepKeep [.report] (weightedStepNext (.move .collectCut)))
        (weightedStepNext (.move .feedUnchanged))
  | .move part => weightedStepPop (weightedStepSource part) <|
      branch (fun r => r.1.isSome) (weightedStepKeep (weightedStepDestination part) (weightedStepNext (.move part)))
        ((weightedStepAfter part).elim weightedStepStop weightedStepNext)
  | .write part => push (weightedStepSlot (weightedStepWritePort part)) (fun _ => weightedStepWriteValue part)
      (weightedStepNext (weightedStepWriteNext part))
  | .separator label => StackIndexEmbedding.statement weightedStepSeparatorSlots
      (weightedStepSeparatorTag.returningStatement .inspect (WeightedStepSeparator.m label))
  | .update label => StackIndexEmbedding.statement weightedStepUpdateSlots
      (weightedStepUpdateTag.returningStatement (.move .parkUpdated) (WeightedStepUpdate.m label))

/-- Separate and charge one weighted demand using the current compact table. -/
abbrev steinerUnaryWeightedStoredStepMachine : FinTM2 where
  K := Fin 59
  k₀ := 52
  k₁ := 53
  Γ _ := WeightedStepSymbol
  Λ := WeightedStepLabel
  main := .fixed
  σ := WeightedStepRegister
  initialState := weightedStepInitial
  m := weightedStepProgram

@[ext]
private structure WeightedStepWords where
  cut : List WeightedStepSymbol := []
  separation : List WeightedStepSymbol := []
  update : List WeightedStepSymbol := []
  updated : List WeightedStepSymbol := []
  input : List WeightedStepSymbol := []
  answer : List WeightedStepSymbol := []
  fixed : List WeightedStepSymbol := []
  stored : List WeightedStepSymbol := []
  staged : List WeightedStepSymbol := []
  cutSave : List WeightedStepSymbol := []
  report : List WeightedStepSymbol := []

private def weightedStepGet (words : WeightedStepWords) : WeightedStepPort → List WeightedStepSymbol
  | .cut => words.cut
  | .separation => words.separation
  | .update => words.update
  | .updated => words.updated
  | .input => words.input
  | .answer => words.answer
  | .fixed => words.fixed
  | .stored => words.stored
  | .staged => words.staged
  | .cutSave => words.cutSave
  | .report => words.report

private def weightedStepPut (words : WeightedStepWords) (port : WeightedStepPort) (data : List WeightedStepSymbol) : WeightedStepWords :=
  match port with
  | .cut => {words with cut := data}
  | .separation => {words with separation := data}
  | .update => {words with update := data}
  | .updated => {words with updated := data}
  | .input => {words with input := data}
  | .answer => {words with answer := data}
  | .fixed => {words with fixed := data}
  | .stored => {words with stored := data}
  | .staged => {words with staged := data}
  | .cutSave => {words with cutSave := data}
  | .report => {words with report := data}

private def weightedStepTapes (words : WeightedStepWords) (i : Fin 59) : List WeightedStepSymbol :=
  if i = 0 then words.cut else if i = 11 then words.separation else if i = 13 then words.update else
  if i = 14 then words.updated else if i = 52 then words.input else if i = 53 then words.answer else
  if i = 54 then words.fixed else if i = 55 then words.stored else if i = 56 then words.staged else
  if i = 57 then words.cutSave else if i = 58 then words.report else []

private def weightedStepCfg (label : Option WeightedStepLabel) (words : WeightedStepWords) : steinerUnaryWeightedStoredStepMachine.Cfg :=
  ⟨label,weightedStepInitial,weightedStepTapes words⟩
private abbrev WeightedStepRun (a b : steinerUnaryWeightedStoredStepMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedStoredStepMachine.step a (some b) time

private def weightedStepOne {a b : steinerUnaryWeightedStoredStepMachine.Cfg}
    (step : steinerUnaryWeightedStoredStepMachine.step a = some b) : WeightedStepRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def weightedStepThen {a b c : steinerUnaryWeightedStoredStepMachine.Cfg} {x y : ℕ}
    (first : WeightedStepRun a b x) (second : WeightedStepRun b c y) : WeightedStepRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def weightedStepWithin {a b : steinerUnaryWeightedStoredStepMachine.Cfg} {x y : ℕ}
    (run : WeightedStepRun a b x) (fits : x ≤ y) : WeightedStepRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem weightedStepTapeRead (words : WeightedStepWords) (port : WeightedStepPort) :
    weightedStepTapes words (weightedStepSlot port) = weightedStepGet words port := by
  cases port <;> rfl

private theorem weightedStepTapeWrite (words : WeightedStepWords) (port : WeightedStepPort) (data : List WeightedStepSymbol) :
    Function.update (weightedStepTapes words) (weightedStepSlot port) data =
      weightedStepTapes (weightedStepPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem weightedStepGetPut (words : WeightedStepWords) (port read : WeightedStepPort) (data : List WeightedStepSymbol) :
    weightedStepGet (weightedStepPut words port data) read = if read = port then data else weightedStepGet words read := by
  cases port <;> cases read <;> rfl

private theorem weightedStepPutPut (words : WeightedStepWords) (port : WeightedStepPort)
    (first second : List WeightedStepSymbol) :
    weightedStepPut (weightedStepPut words port first) port second = weightedStepPut words port second := by
  cases port <;> rfl

private theorem weightedStepWordsEq {a b : WeightedStepWords} (equal : ∀ port, weightedStepGet a port = weightedStepGet b port) :
    a = b :=
  WeightedStepWords.ext
    (equal .cut) (equal .separation) (equal .update) (equal .updated) (equal .input) (equal .answer)
    (equal .fixed) (equal .stored) (equal .staged) (equal .cutSave) (equal .report)

private def weightedStepPrepend (ports : List WeightedStepPort) (data : List WeightedStepSymbol)
    (words : WeightedStepWords) : WeightedStepWords :=
  ports.foldl (fun ws port => weightedStepPut ws port (data++weightedStepGet ws port)) words

private theorem weightedStepPrependRead (ports : List WeightedStepPort) (unique : ports.Nodup)
    (data : List WeightedStepSymbol) (words : WeightedStepWords) (port : WeightedStepPort) :
    weightedStepGet (weightedStepPrepend ports data words) port =
      if port ∈ ports then data++weightedStepGet words port else weightedStepGet words port := by
  induction ports generalizing words with
  | nil => simp [weightedStepPrepend]
  | cons first rest ih =>
    let next := weightedStepPut words first (data++weightedStepGet words first)
    have separate := List.nodup_cons.mp unique
    change weightedStepGet (weightedStepPrepend rest data next) port =
      if port ∈ first::rest then data++weightedStepGet words port else weightedStepGet words port
    rw [ih separate.2,weightedStepGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem weightedStepPrependEmpty (ports : List WeightedStepPort) (unique : ports.Nodup) (words : WeightedStepWords) :
    weightedStepPrepend ports [] words = words := by
  apply weightedStepWordsEq
  intro port
  simp only [weightedStepPrependRead ports unique,List.nil_append,ite_self]

private theorem weightedStepPrependAppend (ports : List WeightedStepPort) (unique : ports.Nodup)
    (first second : List WeightedStepSymbol) (words : WeightedStepWords) :
    weightedStepPrepend ports first (weightedStepPrepend ports second words) = weightedStepPrepend ports (first++second) words := by
  apply weightedStepWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [weightedStepPrependRead ports unique,present,List.append_assoc]

private theorem weightedStepPrependWrite (ports : List WeightedStepPort) (unique : ports.Nodup)
    (part : WeightedStepPort) (apart : part ∉ ports) (prefixWord data : List WeightedStepSymbol) (words : WeightedStepWords) :
    weightedStepPrepend ports prefixWord (weightedStepPut words part data) =
      weightedStepPut (weightedStepPrepend ports prefixWord words) part data := by
  apply weightedStepWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [weightedStepPrependRead ports unique,weightedStepGetPut,apart]
  · simp [weightedStepPrependRead ports unique,weightedStepGetPut,same]

private theorem weightedStepKeepStepAux (ports : List WeightedStepPort) (symbol : WeightedStepSymbol)
    (rest : WeightedStepCode) (words : WeightedStepWords) :
    TM2.stepAux (weightedStepKeep ports rest)
        (some symbol,WeightedStepSeparator.initialState,WeightedStepUpdate.initialState)
        (weightedStepTapes words) =
      TM2.stepAux rest
        (some symbol,WeightedStepSeparator.initialState,WeightedStepUpdate.initialState)
        (weightedStepTapes (weightedStepPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (weightedStepKeep ports rest) _ (Function.update (weightedStepTapes words) (weightedStepSlot port)
        (symbol::weightedStepTapes words (weightedStepSlot port))) = _
    rw [weightedStepTapeRead,weightedStepTapeWrite]
    exact ih _

private theorem weightedStepMoveUnique (part : WeightedStepMove) : (weightedStepDestination part).Nodup := by
  cases part <;> decide +revert

private theorem weightedStepMoveApart (part : WeightedStepMove) : weightedStepSource part ∉ weightedStepDestination part := by
  cases part <;> decide +revert

private theorem weightedStepMoveOne (part : WeightedStepMove) (symbol : WeightedStepSymbol) (tail : List WeightedStepSymbol)
    (words : WeightedStepWords) :
    steinerUnaryWeightedStoredStepMachine.step
      (weightedStepCfg (some (.move part)) (weightedStepPut words (weightedStepSource part) (symbol::tail))) =
      some (weightedStepCfg (some (.move part))
        (weightedStepPut (weightedStepPrepend (weightedStepDestination part) [symbol] words) (weightedStepSource part) tail)) := by
  change some (TM2.stepAux (weightedStepProgram (.move part)) weightedStepInitial
    (weightedStepTapes (weightedStepPut words (weightedStepSource part) (symbol::tail)))) = _
  simp only [weightedStepProgram,weightedStepPop,TM2.stepAux,weightedStepTapeRead,weightedStepGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,weightedStepTapeWrite,weightedStepPutPut]
  rw [weightedStepKeepStepAux,weightedStepPrependWrite _ (weightedStepMoveUnique part) _ (weightedStepMoveApart part)]
  rfl

private theorem weightedStepMoveLast (part : WeightedStepMove) (words : WeightedStepWords) :
    steinerUnaryWeightedStoredStepMachine.step
      (weightedStepCfg (some (.move part)) (weightedStepPut words (weightedStepSource part) [])) =
      some (weightedStepCfg (weightedStepAfter part) (weightedStepPut words (weightedStepSource part) [])) := by
  change some (TM2.stepAux (weightedStepProgram (.move part)) weightedStepInitial
    (weightedStepTapes (weightedStepPut words (weightedStepSource part) []))) = _
  simp only [weightedStepProgram,weightedStepPop,TM2.stepAux,weightedStepTapeRead,weightedStepGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,weightedStepTapeWrite,weightedStepPutPut]
  cases weightedStepAfter part <;> rfl

private def weightedStepMove (part : WeightedStepMove) (word : List WeightedStepSymbol) (words : WeightedStepWords) :
    WeightedStepRun (weightedStepCfg (some (.move part)) (weightedStepPut words (weightedStepSource part) word))
      (weightedStepCfg (weightedStepAfter part) (weightedStepPut
        (weightedStepPrepend (weightedStepDestination part) word.reverse words) (weightedStepSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,weightedStepPrependEmpty _ (weightedStepMoveUnique part)]
    exact weightedStepOne (weightedStepMoveLast part words)
  | cons symbol word ih =>
    have first := weightedStepOne (weightedStepMoveOne part symbol word words)
    have all := weightedStepThen first (ih (weightedStepPrepend (weightedStepDestination part) [symbol] words))
    rw [weightedStepPrependAppend _ (weightedStepMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem weightedStepInit (word : List WeightedStepSymbol) :
    initList steinerUnaryWeightedStoredStepMachine word = weightedStepCfg (some .fixed) {input := word} := by
  apply congrArg (fun stk : Fin 59 → List WeightedStepSymbol =>
    (⟨some .fixed,weightedStepInitial,stk⟩ : steinerUnaryWeightedStoredStepMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem weightedStepHalt (word : List WeightedStepSymbol) :
    haltList steinerUnaryWeightedStoredStepMachine word = weightedStepCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 59 → List WeightedStepSymbol =>
    (⟨none,weightedStepInitial,stk⟩ : steinerUnaryWeightedStoredStepMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem weightedStepIsMark_false {symbol : WeightedStepSymbol} (different : symbol ≠ weightedStepMark) :
    weightedStepIsMark (some symbol) = false := by
  cases symbol with
  | inl marker => cases marker; exact (different rfl).elim
  | inr raw => rfl

private theorem weightedStepReadOne (symbol : WeightedStepSymbol) (tail : List WeightedStepSymbol)
    (words : WeightedStepWords) (different : symbol ≠ weightedStepMark) :
    steinerUnaryWeightedStoredStepMachine.step (weightedStepCfg (some .fixed) {words with input := symbol::tail}) =
      some (weightedStepCfg (some .fixed) {words with input := tail,fixed := symbol::words.fixed}) := by
  change some (TM2.stepAux (weightedStepProgram .fixed) weightedStepInitial
    (weightedStepTapes {words with input := symbol::tail})) = _
  simp only [weightedStepProgram,weightedStepPop,TM2.stepAux,weightedStepTapeRead,weightedStepGet,weightedStepTapeWrite,
    weightedStepPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,weightedStepIsMark_false different,
    Bool.cond_false]
  rw [weightedStepKeepStepAux]
  rfl

private theorem weightedStepEndPrefix (remaining : List WeightedStepSymbol) (words : WeightedStepWords) :
    steinerUnaryWeightedStoredStepMachine.step (weightedStepCfg (some .fixed) {words with input := weightedStepMark::remaining}) =
      some (weightedStepCfg (some (.move .copyStored)) {words with input := remaining}) := by
  change some (⟨some (.move .copyStored),weightedStepInitial,Function.update
    (weightedStepTapes {words with input := weightedStepMark::remaining}) (weightedStepSlot .input) remaining⟩ :
    steinerUnaryWeightedStoredStepMachine.Cfg) = _
  rw [weightedStepTapeWrite]
  rfl

private def weightedStepScan (keys remaining : List WeightedStepSymbol) (words : WeightedStepWords)
    (safe : ∀ s ∈ keys, s ≠ weightedStepMark) :
    WeightedStepRun (weightedStepCfg (some .fixed) {words with input := keys++weightedStepMark::remaining})
      (weightedStepCfg (some (.move .copyStored)) {words with input := remaining,fixed := keys.reverse++words.fixed})
      (keys.length+1) := by
  induction keys generalizing words with
  | nil => exact weightedStepOne (weightedStepEndPrefix remaining words)
  | cons symbol keys ih =>
    have first := weightedStepOne (weightedStepReadOne symbol (keys++weightedStepMark::remaining) words
      (safe symbol List.mem_cons_self))
    have rest := ih {words with fixed := symbol::words.fixed}
      (fun s present => safe s (List.mem_cons_of_mem _ present))
    have both := weightedStepThen first rest
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    apply weightedStepWithin both
    omega

private def weightedStepPrepare (keys table : List WeightedStepSymbol) (safe : ∀ s ∈ keys, s ≠ weightedStepMark) :
    WeightedStepRun (initList steinerUnaryWeightedStoredStepMachine (keys++weightedStepMark::table))
      (weightedStepCfg (some (.move .copyStored)) {fixed := keys.reverse,input := table}) (keys.length+1) := by
  rw [weightedStepInit]
  simpa only [List.append_nil] using weightedStepScan keys table {} safe

private theorem weightedStepSafe (raw : List SteinerWeightedStoredSeparatorSymbol) :
    ∀ s ∈ weightedStepWrap raw, s ≠ weightedStepMark := by
  intro s present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private theorem weightedStepInspectAbsent (table : List WeightedStepSymbol) :
    steinerUnaryWeightedStoredStepMachine.step (weightedStepCfg (some .inspect) {stored := table}) =
      some (weightedStepCfg (some (.move .feedUnchanged)) {stored := table}) := by
  change some (TM2.stepAux (weightedStepProgram .inspect) weightedStepInitial (weightedStepTapes {stored := table})) = _
  simp only [weightedStepProgram,weightedStepPop,TM2.stepAux,weightedStepTapeRead,weightedStepGet,weightedStepTapeWrite,
    weightedStepPut,List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rfl

private theorem weightedStepInspectCut (marker : WeightedStepSymbol) (cut table : List WeightedStepSymbol) :
    steinerUnaryWeightedStoredStepMachine.step (weightedStepCfg (some .inspect) {cut := marker::cut,stored := table}) =
      some (weightedStepCfg (some (.move .collectCut)) {cut := cut,stored := table,report := [marker]}) := by
  change some (TM2.stepAux (weightedStepProgram .inspect) weightedStepInitial
    (weightedStepTapes {cut := marker::cut,stored := table})) = _
  simp only [weightedStepProgram,weightedStepPop,TM2.stepAux,weightedStepTapeRead,weightedStepGet,weightedStepTapeWrite,
    weightedStepPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
  rw [weightedStepKeepStepAux]
  rfl

private theorem weightedStepWriteOne (part : WeightedStepWrite) (words : WeightedStepWords) :
    steinerUnaryWeightedStoredStepMachine.step (weightedStepCfg (some (.write part)) words) =
      some (weightedStepCfg (some (weightedStepWriteNext part))
        (weightedStepPut words (weightedStepWritePort part) (weightedStepWriteValue part::weightedStepGet words (weightedStepWritePort part)))) := by
  change some (TM2.stepAux (weightedStepProgram (.write part)) weightedStepInitial (weightedStepTapes words)) = _
  simp only [weightedStepProgram,TM2.stepAux,weightedStepTapeRead,weightedStepTapeWrite]
  rfl

private theorem weightedStepPassive (state report : List WeightedStepSymbol) (i : Fin 59) (below : i.val < 52) :
    weightedStepTapes {stored := state,report := report} i = [] := by
  have notState : i ≠ (55 : Fin 59) := by intro same; rw [same] at below; omega
  have notReport : i ≠ (58 : Fin 59) := by intro same; rw [same] at below; omega
  simp [weightedStepTapes,notState,notReport]

private theorem weightedStepMount {k : ℕ} {A L R : Type} (slots : Fin k ↪ Fin 59) (below : ∀ i, (slots i).val < 52)
    (tag : StackMachineTag A WeightedStepSymbol L WeightedStepLabel R WeightedStepRegister) (returnTo label : WeightedStepLabel)
    (state report : List WeightedStepSymbol) (port : Fin k) (hostPort : WeightedStepPort) (same : slots port = weightedStepSlot hostPort)
    (word : List A) (cfg : TM2.Cfg (fun _ : Fin k => A) L R)
    (atLabel : (tag.returningConfiguration returnTo cfg).l = some label) (atRegister : tag.writeRegister cfg.var = weightedStepInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn slots tag returnTo (weightedStepTapes {stored := state,report := report}) cfg =
      weightedStepCfg (some label) (weightedStepPut {stored := state,report := report} hostPort (word.map tag.writeSymbol)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton slots tag returnTo _
    (fun i => weightedStepPassive state report _ (below i)) cfg port word label _ atLabel atRegister atTapes,same,weightedStepTapeWrite]
  rfl

private noncomputable def weightedStepRunSeparator (saved : List WeightedStepSymbol)
    {input output : List SteinerWeightedStoredSeparatorSymbol} {time : ℕ}
    (run : TM2OutputsInTime WeightedStepSeparator input (some output) time) :
    WeightedStepRun (weightedStepCfg (some weightedStepSeparatorStart) {separation := weightedStepWrap input,stored := saved})
      (weightedStepCfg (some .inspect) {cut := weightedStepWrap output,stored := saved}) time := by
  have below (i : Fin 52) : (weightedStepSeparatorSlots i).val < 52 := i.isLt
  have first := weightedStepMount weightedStepSeparatorSlots below weightedStepSeparatorTag .inspect weightedStepSeparatorStart
    saved [] 11 .separation rfl input (initList WeightedStepSeparator input) rfl rfl (fun _ => rfl)
  have last := weightedStepMount weightedStepSeparatorSlots below weightedStepSeparatorTag .inspect .inspect
    saved [] 0 .cut rfl output (haltList WeightedStepSeparator output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run weightedStepSeparatorSlots weightedStepSeparatorTag .inspect
    (weightedStepTapes {stored := saved}) (base := WeightedStepSeparator.m) (host := weightedStepProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def weightedStepRunUpdate (report : List WeightedStepSymbol)
    {input output : List SteinerAlignmentSymbol} {time : ℕ}
    (run : TM2OutputsInTime WeightedStepUpdate input (some output) time) :
    WeightedStepRun (weightedStepCfg (some weightedStepUpdateStart) {update := input.map weightedStepStateSymbol,report := report})
      (weightedStepCfg (some (.move .parkUpdated)) {updated := output.map weightedStepStateSymbol,report := report}) time := by
  let ret : WeightedStepLabel := .move .parkUpdated
  have below (i : Fin 20) : (weightedStepUpdateSlots i).val < 52 := i.isLt.trans_le (by decide)
  have first := weightedStepMount weightedStepUpdateSlots below weightedStepUpdateTag ret weightedStepUpdateStart
    [] report 13 .update rfl input (initList WeightedStepUpdate input) rfl rfl (fun _ => rfl)
  have last := weightedStepMount weightedStepUpdateSlots below weightedStepUpdateTag ret ret
    [] report 14 .updated rfl output (haltList WeightedStepUpdate output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run weightedStepUpdateSlots weightedStepUpdateTag ret
    (weightedStepTapes {report := report}) (base := WeightedStepUpdate.m) (host := weightedStepProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted
private def weightedStepCutMark : WeightedStepSymbol := Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
private def weightedStepCutWord {n : ℕ} (cut : List (Fin n × Fin n)) : List WeightedStepSymbol :=
  (encodeSteinerUnaryCutRowStream cut).map (Sum.inr ∘ Sum.inr ∘ Sum.inr)

private theorem weightedStepUpdateInput {n : ℕ} (cut : List (Fin n × Fin n)) (rows : List (BinaryWeightedPairRow (Fin n))) :
    (encodeSteinerUnaryWeightedStateTableUpdate cut rows).map weightedStepStateSymbol =
      weightedStepCutWord cut++weightedStepTableMark::steinerUnaryWeightedStoredStepTable rows := by
  let K : List SteinerAlignmentSymbol := (encodeSteinerUnaryArcRows (cut.map steinerUnaryArcValues)).map Sum.inl
  change (K++Sum.inr (true,true)::encodeSteinerUnaryWeightedStateTable rows).map weightedStepStateSymbol = _
  simp only [List.map_append,List.map_cons,steinerUnaryWeightedStoredStepTable,weightedStepTableMark]
  have key : K.map weightedStepStateSymbol = weightedStepCutWord cut := by
    change ((encodeSteinerUnaryArcRows (cut.map steinerUnaryArcValues)).map Sum.inl).map weightedStepStateSymbol =
      ((encodeSteinerUnaryArcRows (cut.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol).map (Sum.inr ∘ Sum.inr ∘ Sum.inr)
    simp only [List.map_map,Function.comp_def]
    rfl
  rw [key]

private def weightedStepStage (fixed : List SteinerWeightedStoredSeparatorSymbol) (table : List WeightedStepSymbol) :
    let H := weightedStepWrap fixed
    WeightedStepRun (initList steinerUnaryWeightedStoredStepMachine (H++weightedStepMark::table))
      (weightedStepCfg (some weightedStepSeparatorStart) {separation := H++table,stored := table.reverse})
      (2*H.length+2*table.length+4) := by
  let H := weightedStepWrap fixed
  have scan := weightedStepPrepare H table (weightedStepSafe fixed)
  have copy := weightedStepMove .copyStored table {fixed := H.reverse}
  have send := weightedStepMove .feedStored table.reverse {fixed := H.reverse,stored := table.reverse}
  have prepend := weightedStepMove .feedFixed H.reverse {separation := table,stored := table.reverse}
  simp only [weightedStepSource,weightedStepAfter,weightedStepDestination,weightedStepPut,weightedStepGet,weightedStepPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.length_reverse,List.reverse_reverse] at copy send prepend
  have run := weightedStepThen (weightedStepThen (weightedStepThen scan copy) send) prepend
  dsimp only
  apply weightedStepWithin run
  change H.length+1+(table.length+1)+(table.length+1)+(H.length+1) ≤ 2*H.length+2*table.length+4
  omega

private def weightedStepEmit (report table : List WeightedStepSymbol) :
    WeightedStepRun (weightedStepCfg (some (.write .report)) {report := report.reverse,answer := table})
      (haltList steinerUnaryWeightedStoredStepMachine (report++weightedStepMark::table)) (report.length+2) := by
  have mark := weightedStepOne (weightedStepWriteOne .report {report := report.reverse,answer := table})
  have restore := weightedStepMove .feedRecord report.reverse {answer := weightedStepMark::table}
  simp only [weightedStepWriteNext,weightedStepWritePort,weightedStepWriteValue,weightedStepPut,weightedStepGet] at mark
  simp only [weightedStepSource,weightedStepAfter,weightedStepDestination,weightedStepPut,weightedStepGet,weightedStepPrepend,
    List.foldl_cons,List.foldl_nil,List.length_reverse,List.reverse_reverse] at restore
  rw [weightedStepHalt]
  exact weightedStepWithin (weightedStepThen mark restore) (by omega)

private def weightedStepCovered (table : List WeightedStepSymbol) :
    WeightedStepRun (weightedStepCfg (some .inspect) {stored := table.reverse})
      (haltList steinerUnaryWeightedStoredStepMachine (weightedStepMark::table)) (table.length+4) := by
  have inspect := weightedStepOne (weightedStepInspectAbsent table.reverse)
  have restore := weightedStepMove .feedUnchanged table.reverse {}
  have done := weightedStepEmit [] table
  simp only [weightedStepSource,weightedStepAfter,weightedStepDestination,weightedStepPut,weightedStepGet,weightedStepPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.length_reverse,List.reverse_reverse] at restore
  simp only [List.nil_append,List.length_nil] at done
  exact weightedStepWithin (weightedStepThen (weightedStepThen inspect restore) done) (by omega)

private def weightedStepStageUpdate (cut table : List WeightedStepSymbol) :
    WeightedStepRun (weightedStepCfg (some .inspect) {cut := weightedStepCutMark::cut,stored := table.reverse})
      (weightedStepCfg (some weightedStepUpdateStart) {
        update := cut++weightedStepTableMark::table
        report := (weightedStepCutMark::cut).reverse }) (2*cut.length+table.length+5) := by
  let marker := weightedStepCutMark
  let R := (marker::cut).reverse
  have inspect := weightedStepOne (weightedStepInspectCut marker cut table.reverse)
  have collect := weightedStepMove .collectCut cut {stored := table.reverse,report := [marker]}
  have feed := weightedStepMove .feedUpdate table.reverse {cutSave := cut.reverse,report := R}
  have mark := weightedStepOne (weightedStepWriteOne .table {update := table,cutSave := cut.reverse,report := R})
  have cutRun := weightedStepMove .feedCut cut.reverse {update := weightedStepTableMark::table,report := R}
  simp only [weightedStepSource,weightedStepAfter,weightedStepDestination,weightedStepPut,weightedStepGet,weightedStepPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.length_reverse,List.reverse_reverse] at collect feed cutRun
  simp only [weightedStepWriteNext,weightedStepWritePort,weightedStepWriteValue,weightedStepPut,weightedStepGet] at mark
  have reportShape : R = cut.reverse++[marker] := List.reverse_cons
  rw [← reportShape] at collect
  have run := weightedStepThen (weightedStepThen (weightedStepThen (weightedStepThen inspect collect) feed) mark) cutRun
  exact weightedStepWithin run (by omega)

private def weightedStepCompleteUpdate (report table : List WeightedStepSymbol) :
    WeightedStepRun (weightedStepCfg (some (.move .parkUpdated)) {updated := table,report := report.reverse})
      (haltList steinerUnaryWeightedStoredStepMachine (report++weightedStepMark::table)) (2*table.length+report.length+4) := by
  have park := weightedStepMove .parkUpdated table {report := report.reverse}
  have replay := weightedStepMove .feedUpdated table.reverse {report := report.reverse}
  have emit := weightedStepEmit report table
  simp only [weightedStepSource,weightedStepAfter,weightedStepDestination,weightedStepPut,weightedStepGet,weightedStepPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.length_reverse,List.reverse_reverse] at park replay
  exact weightedStepWithin (weightedStepThen (weightedStepThen park replay) emit) (by omega)

private theorem weightedStepReportShape {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    weightedStepWrap (steinerUnaryWeightedStoredSeparatorAnswer arcs free ceiling rows source target supply) =
      match steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
      | none => []
      | some cut => weightedStepCutMark::weightedStepCutWord cut := by
  rw [steinerUnaryWeightedStoredSeparatorAnswer_cut]
  cases steinerWeightedSeparatorRows arcs free ceiling rows source target supply <;>
    simp only [weightedStepWrap,weightedStepCutWord,weightedStepCutMark,List.map_nil,List.map_cons,List.map_map]

private theorem weightedStepClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b le
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))
private theorem weightedStepReportLength {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    (weightedStepWrap (steinerUnaryWeightedStoredSeparatorAnswer arcs free ceiling rows source target supply)).length ≤
      (weightedStepWrap (encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling [] source target supply)).length := by
  simp only [weightedStepWrap,List.length_map]
  exact (steinerUnaryWeightedStoredSeparatorAnswer_length_le arcs free ceiling rows source target supply).trans
    (steinerUnaryWeightedStoredSeparator_fixed_length arcs free ceiling source target supply)

private theorem weightedStepNextLength {n : ℕ} (cut : List (Fin n × Fin n)) (rows : List (BinaryWeightedPairRow (Fin n))) :
    (steinerUnaryWeightedStoredStepTable (steinerChargeWeightedStateRows cut rows)).length ≤ 2*(steinerUnaryWeightedStoredStepTable rows).length := by
  simpa only [steinerUnaryWeightedStoredStepTable,List.length_map,steinerUnaryWeightedStateTableAnswer] using
    steinerUnaryWeightedStateTableAnswer_length_le cut rows

private theorem weightedStepAnswerShape {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    steinerUnaryWeightedStoredStepAnswer arcs free ceiling rows source target supply =
      match steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
      | none => weightedStepMark::steinerUnaryWeightedStoredStepTable rows
      | some cut => (weightedStepCutMark::weightedStepCutWord cut)++weightedStepMark::
          steinerUnaryWeightedStoredStepTable (steinerChargeWeightedStateRows cut rows) := by
  unfold steinerUnaryWeightedStoredStepAnswer steinerWeightedStoredStepRows
  rw [weightedStepReportShape]
  cases steinerWeightedSeparatorRows arcs free ceiling rows source target supply <;> rfl

/-- Encode one reported cut, including the marker for an empty reported cut. -/
def steinerUnaryWeightedStoredStepReport {n : ℕ} (cut : List (Fin n × Fin n)) : List SteinerWeightedStoredStepSymbol :=
  weightedStepCutMark::weightedStepCutWord cut

/-- The step output has a report boundary followed by the exact next stored table. -/
theorem steinerUnaryWeightedStoredStepAnswer_components {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    steinerUnaryWeightedStoredStepAnswer arcs free ceiling rows source target supply =
      match steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
      | none => Sum.inl ()::steinerUnaryWeightedStoredStepTable rows
      | some cut => steinerUnaryWeightedStoredStepReport cut++Sum.inl ()::
          steinerUnaryWeightedStoredStepTable (steinerChargeWeightedStateRows cut rows) :=
  weightedStepAnswerShape arcs free ceiling rows source target supply

/-- The report and next compact table together fit within twice the supplied frame. -/
theorem steinerUnaryWeightedStoredStepAnswer_length_le {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    (steinerUnaryWeightedStoredStepAnswer arcs free ceiling rows source target supply).length ≤
      2*(encodeSteinerUnaryWeightedStoredStep arcs free ceiling rows source target supply).length := by
  have report := weightedStepReportLength arcs free ceiling rows source target supply
  rw [weightedStepAnswerShape,encodeSteinerUnaryWeightedStoredStep]
  rw [weightedStepReportShape] at report
  cases found : steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
  | none => simp only [List.length_append,List.length_cons]; omega
  | some cut =>
    have next := weightedStepNextLength cut rows
    simp only [found,List.length_cons] at report
    simp only [List.length_append,List.length_cons]
    omega

/-- Bound one separation, one selected update, and the transfer of their exact stored frames. -/
noncomputable def steinerUnaryWeightedStoredStepTime (size : ℕ) : ℕ :=
  steinerUnaryWeightedStoredSeparatorMachine_polytime.time.eval size+
    steinerUnaryWeightedStateTableMachine_polytime.time.eval size+8*size+16

/-- The native step reports the exact cut and returns the next compact weighted table. -/
noncomputable def steinerUnaryWeightedStoredStepMachine_run {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    let input := encodeSteinerUnaryWeightedStoredStep arcs free ceiling rows source target supply
    TM2OutputsInTime steinerUnaryWeightedStoredStepMachine input (some (steinerUnaryWeightedStoredStepAnswer
      arcs free ceiling rows source target supply)) (steinerUnaryWeightedStoredStepTime input.length) := by
  let h := encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling [] source target supply
  let H := weightedStepWrap h
  let S := steinerUnaryWeightedStoredStepTable rows
  let I := encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling rows source target supply
  let O := steinerUnaryWeightedStoredSeparatorAnswer arcs free ceiling rows source target supply
  let X := (encodeSteinerUnaryWeightedStoredStep arcs free ceiling rows source target supply).length
  let p := steinerUnaryWeightedStoredSeparatorMachine_polytime.time
  let q := steinerUnaryWeightedStateTableMachine_polytime.time
  have size : X = H.length+S.length+1 := by
    change (H++weightedStepMark::S).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have sepFrame : weightedStepWrap I = H++S := by
    change weightedStepWrap (encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling rows source target supply) = _
    rw [encodeSteinerUnaryWeightedStoredSeparator_append]
    simp only [weightedStepWrap,H,S,steinerUnaryWeightedStoredStepTable,List.map_append,List.map_map,Function.comp_def]
    rfl
  have sepSize : I.length = H.length+S.length := by
    have shape := congrArg List.length sepFrame
    simpa only [weightedStepWrap,List.length_map,List.length_append] using shape
  have first := weightedStepStage h S
  have native : TM2OutputsInTime WeightedStepSeparator I (some O) (p.eval I.length) := by
    have exact := steinerUnaryWeightedStoredSeparatorMachine_polytime.outputsFun ⟨n,arcs,free,ceiling,rows,source,target,supply⟩
    change TM2OutputsInTime WeightedStepSeparator (I.map id) (some (O.map id)) (p.eval I.length) at exact
    simpa only [List.map_id] using exact
  have separate := weightedStepRunSeparator S.reverse native
  rw [sepFrame] at separate
  have ready := weightedStepThen first separate
  have sepWork : p.eval I.length ≤ p.eval X := weightedStepClockMono p (by omega)
  have cutShape := weightedStepReportShape arcs free ceiling rows source target supply
  change weightedStepWrap O = _ at cutShape
  have cutFit := weightedStepReportLength arcs free ceiling rows source target supply
  change (weightedStepWrap O).length ≤ H.length at cutFit
  change WeightedStepRun (initList steinerUnaryWeightedStoredStepMachine (H++weightedStepMark::S))
    (haltList steinerUnaryWeightedStoredStepMachine (steinerUnaryWeightedStoredStepAnswer arcs free ceiling rows source target supply))
    (p.eval X+q.eval X+8*X+16)
  rw [weightedStepAnswerShape]
  cases cut : steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
  | none =>
    have report : weightedStepWrap O = [] := by simpa only [cut] using cutShape
    rw [report] at ready
    have run := weightedStepThen ready (weightedStepCovered S)
    apply weightedStepWithin run
    change 2*H.length+2*S.length+4+p.eval I.length+(S.length+4) ≤ _
    omega
  | some chosen =>
    let D := weightedStepCutWord chosen
    let R := weightedStepCutMark::D
    let U := steinerUnaryWeightedStoredStepTable (steinerChargeWeightedStateRows chosen rows)
    let query := encodeSteinerUnaryWeightedStateTableUpdate chosen rows
    let updated := steinerUnaryWeightedStateTableAnswer chosen rows
    have report : weightedStepWrap O = R := by simpa only [cut,R,D] using cutShape
    rw [report] at ready cutFit
    have updateFrame : query.map weightedStepStateSymbol = D++weightedStepTableMark::S := weightedStepUpdateInput chosen rows
    have updateSize : query.length = D.length+S.length+1 := by
      have shape := congrArg List.length updateFrame
      simp only [List.length_map,List.length_append,List.length_cons] at shape
      omega
    have reportSize : R.length = D.length+1 := rfl
    have updateWork : q.eval query.length ≤ q.eval X := weightedStepClockMono q (by omega)
    have encodedFits : U.length ≤ 2*S.length := weightedStepNextLength chosen rows
    have stage := weightedStepStageUpdate D S
    have nativeUpdate : TM2OutputsInTime WeightedStepUpdate query (some updated) (q.eval query.length) := by
      have exact := steinerUnaryWeightedStateTableMachine_polytime.outputsFun ⟨n,chosen,rows⟩
      change TM2OutputsInTime WeightedStepUpdate (query.map id) (some (updated.map id)) (q.eval query.length) at exact
      simpa only [List.map_id] using exact
    have advance := weightedStepRunUpdate R.reverse nativeUpdate
    rw [updateFrame] at advance
    have finish := weightedStepCompleteUpdate R U
    have run := weightedStepThen (weightedStepThen (weightedStepThen ready stage) advance) finish
    apply weightedStepWithin run
    change 2*H.length+2*S.length+4+p.eval I.length+(2*D.length+S.length+5)+q.eval query.length+
      (2*U.length+R.length+4) ≤ _
    omega

/-- One complete weighted step has a uniform native polynomial bound in its supplied frame. -/
noncomputable def steinerUnaryWeightedStoredStepMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List Bool × List (BinaryWeightedPairRow (Fin n)) ×
          Fin n × Fin n × ℕ =>
        match request with
        | ⟨_,arcs,free,ceiling,rows,source,target,supply⟩ =>
          encodeSteinerUnaryWeightedStoredStep arcs free ceiling rows source target supply)
      id (fun request => match request with
        | ⟨_,arcs,free,ceiling,rows,source,target,supply⟩ =>
          steinerUnaryWeightedStoredStepAnswer arcs free ceiling rows source target supply) where
  tm := steinerUnaryWeightedStoredStepMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryWeightedStoredSeparatorMachine_polytime.time+steinerUnaryWeightedStateTableMachine_polytime.time+
    Polynomial.C 8*Polynomial.X+Polynomial.C 16
  outputsFun request := by
    rcases request with ⟨n,arcs,free,ceiling,rows,source,target,supply⟩
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryWeightedStoredStepTime] using steinerUnaryWeightedStoredStepMachine_run arcs free ceiling rows source target supply

end OnlineReachabilityPreservers
