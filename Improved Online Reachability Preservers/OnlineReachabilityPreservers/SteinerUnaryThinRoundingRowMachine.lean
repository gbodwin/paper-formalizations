import OnlineReachabilityPreservers.SteinerBinaryThinRoundingTestMachine
import OnlineReachabilityPreservers.SteinerSeedWordValues
import OnlineReachabilityPreservers.SteinerUnaryLoadAddressMachine

/-! Read one original row-major load and test that arc's supplied rounding sample. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private def thinRoundingRowLoad (cells : List (List Bool)) (base row column : ℕ) : List Bool :=
  (cells[column+base*row]?).getD []

/-- An absent cell has the same zero load as the metered row query. -/
def steinerThinRoundingRowDecision (cells : List (List Bool)) (base row column : ℕ) (sample factor : List Bool) : Bool :=
  (thinThresholdTestWithBinaryWork sample factor (thinRoundingRowLoad cells base row column)).1

/-- The indexed native row query and the original binary lookup yield the same flag. -/
theorem steinerThinRoundingRowDecision_binary (cells : List (List Bool)) (base row column sample factor : List Bool) :
    steinerThinRoundingRowDecision cells (binaryWordValue base) (binaryWordValue row) (binaryWordValue column) sample factor =
      (thinThresholdTestWithBinaryWork sample factor ((thinLoadAccessWithBinaryWork cells base row column none).1.1.getD [])).1 := by
  let address := binaryPairAddressWithWork base row column
  have value := (binaryPairAddressWithWork_spec base row column).1
  have index := (accessBinaryIndexedListWithWork_spec (none : Option (List Bool)) address.1 cells).1
  change binaryWordValue address.1 = _ at value
  rw [value] at index
  unfold steinerThinRoundingRowDecision thinRoundingRowLoad thinLoadAccessWithBinaryWork
  change _ = (thinThresholdTestWithBinaryWork sample factor
    ((accessBinaryIndexedListWithWork none address.1 cells).1.1.getD [])).1
  rw [index]

/-- A decoded table gives the exact rounding inequality on the reference arc load. -/
theorem steinerThinRoundingRowDecision_value {n width : ℕ} (table : FinThinLoadTable n) (cells : List (List Bool))
    (arc : Fin n × Fin n) (sample factor : List Bool) (encoded : EncodesThinLoadTable table cells width) :
    steinerThinRoundingRowDecision cells n arc.1.val arc.2.val sample factor =
      decide (binaryWordValue sample < binaryWordValue factor*2^(table.read arc)) := by
  let index := arc.2.val+n*arc.1.val
  have inside : index < table.val.size := table.property.symm ▸ (finProdFinEquiv arc).isLt
  have stored : cells[index]?.map binaryWordValue = some (table.read arc) := by
    rw [← List.getElem?_map,encoded.1,Array.getElem?_toList,Array.getElem?_eq_getElem inside]
    rfl
  have value : binaryWordValue (cells[index]?.getD []) = table.read arc := by
    cases found : cells[index]? with
    | none => rw [found] at stored; contradiction
    | some word =>
      rw [found] at stored
      exact Option.some.inj stored
  unfold steinerThinRoundingRowDecision
  rw [(thinThresholdTestWithBinaryWork_spec sample factor _).1]
  change decide (binaryWordValue sample < binaryWordValue factor*2^(binaryWordValue (cells[index]?.getD []))) = _
  rw [value]

private abbrev RoundLoadSymbol := SteinerGraphSeedStartSymbol
private def roundLoadMark : RoundLoadSymbol := Sum.inl ()
private def roundLoadEnd : RoundLoadSymbol := steinerGraphSeedWordSymbol none
private def roundLoadDigits (word : List Bool) : List RoundLoadSymbol :=
  word.map (steinerGraphSeedWordSymbol ∘ some)

/-- The factor and sample precede the original row-major table request. -/
def encodeSteinerUnaryThinRoundingRow (cells : List (List Bool)) (base row column : ℕ) (sample factor : List Bool) :
    List RoundLoadSymbol :=
  roundLoadDigits factor++roundLoadMark::(roundLoadDigits sample++roundLoadMark::
    (encodeSteinerUnaryLoadAddress cells base row column).map steinerGraphSeedWordSymbol)

def steinerUnaryThinRoundingRowAnswer (cells : List (List Bool)) (base row column : ℕ) (sample factor : List Bool) :
    List RoundLoadSymbol :=
  [steinerGraphSeedWordSymbol (some (steinerThinRoundingRowDecision cells base row column sample factor))]

private theorem roundLoadPeeled (cells : List (List Bool)) (base row column : ℕ) :
    ((steinerUnaryLoadAddressAnswer cells base row column).map steinerGraphSeedWordSymbol).tail =
      roundLoadDigits (thinRoundingRowLoad cells base row column) := by
  change ((encodeSteinerUnaryBitWordLookupOutput cells[column+base*row]?).map steinerGraphSeedWordSymbol).tail = _
  unfold thinRoundingRowLoad
  cases cells[column+base*row]? with
  | none => rfl
  | some word => simp only [encodeSteinerUnaryBitWordLookupOutput,List.map_cons,List.tail_cons,Option.getD_some,
      roundLoadDigits,List.map_map]

private theorem roundLoadWordLength (cells : List (List Bool)) (base row column : ℕ) :
    (thinRoundingRowLoad cells base row column).length ≤ (encodeSteinerUnaryBitCells cells).length := by
  unfold thinRoundingRowLoad
  cases found : cells[column+base*row]? with
  | none => exact Nat.zero_le _
  | some word =>
    have single : List.Sublist [word] cells := List.singleton_sublist.mpr (List.mem_of_getElem? found)
    have size := (single.flatMap (fun bits => bits.map some++[none])).length_le
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,List.length_map,List.length_cons,
      List.length_nil] at size
    exact (Nat.le_succ _).trans size

private theorem roundLoadDigitsSafe (word : List Bool) : ∀ s ∈ roundLoadDigits word, s ≠ roundLoadMark := by
  intro s present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private abbrev RoundLoadRead := steinerUnaryLoadAddressMachine
private abbrev RoundLoadTest := steinerBinaryThinRoundingTestMachine
private instance : Fintype RoundLoadRead.Λ := RoundLoadRead.ΛFin
private instance : Fintype RoundLoadRead.σ := RoundLoadRead.σFin
private instance : Fintype RoundLoadTest.Λ := RoundLoadTest.ΛFin
private instance : Fintype RoundLoadTest.σ := RoundLoadTest.σFin

private inductive RoundLoadMove where
  | archiveLoad | feedSample | feedLoad | feedFactor
  deriving DecidableEq

private instance : Fintype RoundLoadMove where
  elems := {.archiveLoad,.feedSample,.feedLoad,.feedFactor}
  complete := by intro part; cases part <;> simp

private inductive RoundLoadField where
  | factor | sample
  deriving DecidableEq

private instance : Fintype RoundLoadField where
  elems := {.factor,.sample}
  complete := by intro field; cases field <;> simp

private inductive RoundLoadLabel where
  | field (field : RoundLoadField) | move (part : RoundLoadMove)
  | peel | loadEnd | factorEnd | finish
  | read (label : RoundLoadRead.Λ) | test (label : RoundLoadTest.Λ)
  deriving Fintype

private inductive RoundLoadPort where
  | live | factor | sample | load
  deriving DecidableEq

private def roundLoadSlot : RoundLoadPort → Fin 12
  | .live => 0
  | .factor => 9
  | .sample => 10
  | .load => 11

private abbrev RoundLoadRegister := Option RoundLoadSymbol × RoundLoadRead.σ × RoundLoadTest.σ
private abbrev RoundLoadCode := StackMachineTag.Program (Fin 12) RoundLoadSymbol RoundLoadLabel RoundLoadRegister

private def roundLoadInitial : RoundLoadRegister := (none,RoundLoadRead.initialState,RoundLoadTest.initialState)
private def roundLoadNext (label : RoundLoadLabel) : RoundLoadCode := load (fun _ => roundLoadInitial) (goto fun _ => label)
private def roundLoadStop : RoundLoadCode := load (fun _ => roundLoadInitial) halt
private def roundLoadPop (port : RoundLoadPort) (rest : RoundLoadCode) : RoundLoadCode :=
  pop (roundLoadSlot port) (fun _ s => (s,RoundLoadRead.initialState,RoundLoadTest.initialState)) rest
private def roundLoadKeep (ports : List RoundLoadPort) (rest : RoundLoadCode) : RoundLoadCode :=
  ports.foldr (fun port code => push (roundLoadSlot port) (fun r => r.1.getD roundLoadMark) code) rest

private def roundLoadReadStart : RoundLoadLabel := .read RoundLoadRead.main
private def roundLoadTestStart : RoundLoadLabel := .test RoundLoadTest.main

private def roundLoadFieldMore : RoundLoadField → List RoundLoadPort
  | .factor => [.factor]
  | .sample => [.sample]
private def roundLoadFieldEnd (_ : RoundLoadField) : List RoundLoadPort := []
private def roundLoadFieldToken (_ : RoundLoadField) : RoundLoadSymbol := roundLoadMark
private def roundLoadFieldAfter : RoundLoadField → RoundLoadLabel
  | .factor => .field .sample
  | .sample => roundLoadReadStart

private def roundLoadSource : RoundLoadMove → RoundLoadPort
  | .archiveLoad => .live
  | .feedSample => .sample
  | .feedLoad => .load
  | .feedFactor => .factor

private def roundLoadDestination : RoundLoadMove → List RoundLoadPort
  | .archiveLoad => [.load]
  | .feedSample | .feedLoad | .feedFactor => [.live]

private def roundLoadAfter : RoundLoadMove → Option RoundLoadLabel
  | .archiveLoad => some (.move .feedSample)
  | .feedSample => some .loadEnd
  | .feedLoad => some .factorEnd
  | .feedFactor => some roundLoadTestStart

private def roundLoadDecode : RoundLoadSymbol → Option (Option Bool)
  | Sum.inr (Sum.inr (Sum.inr symbol)) => some symbol
  | _ => none

private def roundLoadReadTag :
    StackMachineTag (Option Bool) RoundLoadSymbol RoundLoadRead.Λ RoundLoadLabel RoundLoadRead.σ RoundLoadRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol := roundLoadDecode
  writeRegister r := (none,r,RoundLoadTest.initialState)
  readRegister r := r.2.1
  writeLabel := .read
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundLoadTestTag :
    StackMachineTag (Option Bool) RoundLoadSymbol RoundLoadTest.Λ RoundLoadLabel RoundLoadTest.σ RoundLoadRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol := roundLoadDecode
  writeRegister r := (none,RoundLoadRead.initialState,r)
  readRegister r := r.2.2
  writeLabel := .test
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundLoadSlots : Fin 9 ↪ Fin 12 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) same)

private def roundLoadReadCode : RoundLoadLabel → StackMachineTag.Program (Fin 9) RoundLoadSymbol RoundLoadLabel RoundLoadRegister
  | .read label => roundLoadReadTag.returningStatement .peel (RoundLoadRead.m label)
  | _ => halt

private def roundLoadTestCode : RoundLoadLabel → StackMachineTag.Program (Fin 9) RoundLoadSymbol RoundLoadLabel RoundLoadRegister
  | .test label => roundLoadTestTag.returningStatement .finish (RoundLoadTest.m label)
  | _ => halt

private def roundLoadProgram : RoundLoadLabel → RoundLoadCode
  | .field field => roundLoadPop .live <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some (roundLoadFieldToken field)))
          (roundLoadKeep (roundLoadFieldEnd field) (roundLoadNext (roundLoadFieldAfter field)))
          (roundLoadKeep (roundLoadFieldMore field) (roundLoadNext (.field field))))
        roundLoadStop
  | .move part => roundLoadPop (roundLoadSource part) <|
      branch (fun r => r.1.isSome) (roundLoadKeep (roundLoadDestination part) (roundLoadNext (.move part)))
        ((roundLoadAfter part).elim roundLoadStop roundLoadNext)
  | .peel => roundLoadPop .live (roundLoadNext (.move .archiveLoad))
  | .loadEnd => push (roundLoadSlot .live) (fun _ => roundLoadEnd) (roundLoadNext (.move .feedLoad))
  | .factorEnd => push (roundLoadSlot .live) (fun _ => roundLoadEnd) (roundLoadNext (.move .feedFactor))
  | .finish => roundLoadStop
  | .read label => StackIndexEmbedding.statement roundLoadSlots (roundLoadReadCode (.read label))
  | .test label => StackIndexEmbedding.statement roundLoadSlots (roundLoadTestCode (.test label))

/-- The row-major read supplies the exact load to the native rounding comparison. -/
abbrev steinerUnaryThinRoundingRowMachine : FinTM2 where
  K := Fin 12
  k₀ := 0
  k₁ := 0
  Γ _ := RoundLoadSymbol
  Λ := RoundLoadLabel
  main := .field .factor
  σ := RoundLoadRegister
  initialState := roundLoadInitial
  m := roundLoadProgram

@[ext]
private structure RoundLoadWords where
  live : List RoundLoadSymbol := []
  factor : List RoundLoadSymbol := []
  sample : List RoundLoadSymbol := []
  load : List RoundLoadSymbol := []

private def roundLoadGet (words : RoundLoadWords) : RoundLoadPort → List RoundLoadSymbol
  | .live => words.live
  | .factor => words.factor
  | .sample => words.sample
  | .load => words.load

private def roundLoadPut (words : RoundLoadWords) (port : RoundLoadPort) (word : List RoundLoadSymbol) : RoundLoadWords :=
  match port with
  | .live => {words with live := word}
  | .factor => {words with factor := word}
  | .sample => {words with sample := word}
  | .load => {words with load := word}

private def roundLoadTapes (words : RoundLoadWords) (i : Fin 12) : List RoundLoadSymbol :=
  if i = 0 then words.live else if i = 9 then words.factor else if i = 10 then words.sample else if i = 11 then words.load else []

private def roundLoadCfg (label : Option RoundLoadLabel) (words : RoundLoadWords) : steinerUnaryThinRoundingRowMachine.Cfg :=
  ⟨label,roundLoadInitial,roundLoadTapes words⟩

private abbrev RoundLoadRun (a b : steinerUnaryThinRoundingRowMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinRoundingRowMachine.step a (some b) time

private def roundLoadOne {a b : steinerUnaryThinRoundingRowMachine.Cfg}
    (step : steinerUnaryThinRoundingRowMachine.step a = some b) : RoundLoadRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def roundLoadThen {a b c : steinerUnaryThinRoundingRowMachine.Cfg} {x y : ℕ}
    (first : RoundLoadRun a b x) (second : RoundLoadRun b c y) : RoundLoadRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def roundLoadWithin {a b : steinerUnaryThinRoundingRowMachine.Cfg} {x y : ℕ}
    (run : RoundLoadRun a b x) (fits : x ≤ y) : RoundLoadRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem roundLoadTapeRead (words : RoundLoadWords) (port : RoundLoadPort) :
    roundLoadTapes words (roundLoadSlot port) = roundLoadGet words port := by
  cases port <;> rfl

private theorem roundLoadTapeWrite (words : RoundLoadWords) (port : RoundLoadPort) (data : List RoundLoadSymbol) :
    Function.update (roundLoadTapes words) (roundLoadSlot port) data =
      roundLoadTapes (roundLoadPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem roundLoadGetPut (words : RoundLoadWords) (port read : RoundLoadPort) (data : List RoundLoadSymbol) :
    roundLoadGet (roundLoadPut words port data) read = if read = port then data else roundLoadGet words read := by
  cases port <;> cases read <;> rfl

private theorem roundLoadPutPut (words : RoundLoadWords) (port : RoundLoadPort)
    (first second : List RoundLoadSymbol) :
    roundLoadPut (roundLoadPut words port first) port second = roundLoadPut words port second := by
  cases port <;> rfl

private theorem roundLoadWordsEq {a b : RoundLoadWords} (equal : ∀ port, roundLoadGet a port = roundLoadGet b port) :
    a = b :=
  RoundLoadWords.ext
    (equal .live) (equal .factor) (equal .sample) (equal .load)

private def roundLoadPrepend (ports : List RoundLoadPort) (data : List RoundLoadSymbol)
    (words : RoundLoadWords) : RoundLoadWords :=
  ports.foldl (fun ws port => roundLoadPut ws port (data++roundLoadGet ws port)) words

private theorem roundLoadPrependRead (ports : List RoundLoadPort) (unique : ports.Nodup)
    (data : List RoundLoadSymbol) (words : RoundLoadWords) (port : RoundLoadPort) :
    roundLoadGet (roundLoadPrepend ports data words) port =
      if port ∈ ports then data++roundLoadGet words port else roundLoadGet words port := by
  induction ports generalizing words with
  | nil => simp [roundLoadPrepend]
  | cons first rest ih =>
    let next := roundLoadPut words first (data++roundLoadGet words first)
    have separate := List.nodup_cons.mp unique
    change roundLoadGet (roundLoadPrepend rest data next) port =
      if port ∈ first::rest then data++roundLoadGet words port else roundLoadGet words port
    rw [ih separate.2,roundLoadGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem roundLoadPrependEmpty (ports : List RoundLoadPort) (unique : ports.Nodup) (words : RoundLoadWords) :
    roundLoadPrepend ports [] words = words := by
  apply roundLoadWordsEq
  intro port
  simp only [roundLoadPrependRead ports unique,List.nil_append,ite_self]

private theorem roundLoadPrependAppend (ports : List RoundLoadPort) (unique : ports.Nodup)
    (first second : List RoundLoadSymbol) (words : RoundLoadWords) :
    roundLoadPrepend ports first (roundLoadPrepend ports second words) = roundLoadPrepend ports (first++second) words := by
  apply roundLoadWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [roundLoadPrependRead ports unique,present,List.append_assoc]

private theorem roundLoadPrependWrite (ports : List RoundLoadPort) (unique : ports.Nodup)
    (part : RoundLoadPort) (apart : part ∉ ports) (prefixWord data : List RoundLoadSymbol) (words : RoundLoadWords) :
    roundLoadPrepend ports prefixWord (roundLoadPut words part data) =
      roundLoadPut (roundLoadPrepend ports prefixWord words) part data := by
  apply roundLoadWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [roundLoadPrependRead ports unique,roundLoadGetPut,apart]
  · simp [roundLoadPrependRead ports unique,roundLoadGetPut,same]

private theorem roundLoadKeepStepAux (ports : List RoundLoadPort) (symbol : RoundLoadSymbol)
    (rest : RoundLoadCode) (words : RoundLoadWords) :
    TM2.stepAux (roundLoadKeep ports rest)
        (some symbol,RoundLoadRead.initialState,RoundLoadTest.initialState)
        (roundLoadTapes words) =
      TM2.stepAux rest
        (some symbol,RoundLoadRead.initialState,RoundLoadTest.initialState)
        (roundLoadTapes (roundLoadPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (roundLoadKeep ports rest) _ (Function.update (roundLoadTapes words) (roundLoadSlot port)
        (symbol::roundLoadTapes words (roundLoadSlot port))) = _
    rw [roundLoadTapeRead,roundLoadTapeWrite]
    exact ih _

private theorem roundLoadMoveUnique (part : RoundLoadMove) : (roundLoadDestination part).Nodup := by
  cases part <;> decide +revert

private theorem roundLoadMoveApart (part : RoundLoadMove) : roundLoadSource part ∉ roundLoadDestination part := by
  cases part <;> decide +revert

private theorem roundLoadMoveOne (part : RoundLoadMove) (symbol : RoundLoadSymbol) (tail : List RoundLoadSymbol)
    (words : RoundLoadWords) :
    steinerUnaryThinRoundingRowMachine.step
      (roundLoadCfg (some (.move part)) (roundLoadPut words (roundLoadSource part) (symbol::tail))) =
      some (roundLoadCfg (some (.move part))
        (roundLoadPut (roundLoadPrepend (roundLoadDestination part) [symbol] words) (roundLoadSource part) tail)) := by
  change some (TM2.stepAux (roundLoadProgram (.move part)) roundLoadInitial
    (roundLoadTapes (roundLoadPut words (roundLoadSource part) (symbol::tail)))) = _
  simp only [roundLoadProgram,roundLoadPop,TM2.stepAux,roundLoadTapeRead,roundLoadGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,roundLoadTapeWrite,roundLoadPutPut]
  rw [roundLoadKeepStepAux,roundLoadPrependWrite _ (roundLoadMoveUnique part) _ (roundLoadMoveApart part)]
  rfl

private theorem roundLoadMoveLast (part : RoundLoadMove) (words : RoundLoadWords) :
    steinerUnaryThinRoundingRowMachine.step
      (roundLoadCfg (some (.move part)) (roundLoadPut words (roundLoadSource part) [])) =
      some (roundLoadCfg (roundLoadAfter part) (roundLoadPut words (roundLoadSource part) [])) := by
  change some (TM2.stepAux (roundLoadProgram (.move part)) roundLoadInitial
    (roundLoadTapes (roundLoadPut words (roundLoadSource part) []))) = _
  simp only [roundLoadProgram,roundLoadPop,TM2.stepAux,roundLoadTapeRead,roundLoadGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,roundLoadTapeWrite,roundLoadPutPut]
  cases roundLoadAfter part <;> rfl

private def roundLoadMove (part : RoundLoadMove) (word : List RoundLoadSymbol) (words : RoundLoadWords) :
    RoundLoadRun (roundLoadCfg (some (.move part)) (roundLoadPut words (roundLoadSource part) word))
      (roundLoadCfg (roundLoadAfter part) (roundLoadPut
        (roundLoadPrepend (roundLoadDestination part) word.reverse words) (roundLoadSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,roundLoadPrependEmpty _ (roundLoadMoveUnique part)]
    exact roundLoadOne (roundLoadMoveLast part words)
  | cons symbol word ih =>
    have first := roundLoadOne (roundLoadMoveOne part symbol word words)
    have all := roundLoadThen first (ih (roundLoadPrepend (roundLoadDestination part) [symbol] words))
    rw [roundLoadPrependAppend _ (roundLoadMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem roundLoadMoreUnique (field : RoundLoadField) : (roundLoadFieldMore field).Nodup := by
  cases field <;> decide

private theorem roundLoadEndUnique (field : RoundLoadField) : (roundLoadFieldEnd field).Nodup := by
  cases field <;> decide

private theorem roundLoadMoreApart (field : RoundLoadField) : .live ∉ roundLoadFieldMore field := by
  cases field <;> decide

private theorem roundLoadEndApart (field : RoundLoadField) : .live ∉ roundLoadFieldEnd field := by
  cases field <;> decide

private theorem roundLoadReadOne (field : RoundLoadField) (symbol : RoundLoadSymbol) (remaining : List RoundLoadSymbol)
    (words : RoundLoadWords) (different : symbol ≠ roundLoadFieldToken field) :
    steinerUnaryThinRoundingRowMachine.step
      (roundLoadCfg (some (.field field)) (roundLoadPut words .live (symbol::remaining))) =
      some (roundLoadCfg (some (.field field))
        (roundLoadPut (roundLoadPrepend (roundLoadFieldMore field) [symbol] words) .live remaining)) := by
  change some (TM2.stepAux (roundLoadProgram (.field field)) roundLoadInitial (roundLoadTapes
    (roundLoadPut words .live (symbol::remaining)))) = _
  simp only [roundLoadProgram,roundLoadPop,TM2.stepAux,roundLoadTapeRead,roundLoadGetPut,ite_true,roundLoadTapeWrite,
    roundLoadPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
    Option.some.injEq,different,decide_false,Bool.cond_false]
  rw [roundLoadKeepStepAux,roundLoadPrependWrite _ (roundLoadMoreUnique field) _ (roundLoadMoreApart field)]
  rfl

private theorem roundLoadReadLast (field : RoundLoadField) (remaining : List RoundLoadSymbol) (words : RoundLoadWords) :
    steinerUnaryThinRoundingRowMachine.step (roundLoadCfg (some (.field field))
      (roundLoadPut words .live (roundLoadFieldToken field::remaining))) =
      some (roundLoadCfg (some (roundLoadFieldAfter field))
        (roundLoadPut (roundLoadPrepend (roundLoadFieldEnd field) [roundLoadFieldToken field] words)
          .live remaining)) := by
  change some (TM2.stepAux (roundLoadProgram (.field field)) roundLoadInitial (roundLoadTapes
    (roundLoadPut words .live (roundLoadFieldToken field::remaining)))) = _
  simp only [roundLoadProgram,roundLoadPop,TM2.stepAux,roundLoadTapeRead,roundLoadGetPut,ite_true,roundLoadTapeWrite,
    roundLoadPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,decide_true,Bool.cond_true]
  rw [roundLoadKeepStepAux,roundLoadPrependWrite _ (roundLoadEndUnique field) _ (roundLoadEndApart field)]
  rfl

private def roundLoadScan (field : RoundLoadField) (data remaining : List RoundLoadSymbol) (words : RoundLoadWords)
    (noEnd : ∀ s ∈ data, s ≠ roundLoadFieldToken field) :
    RoundLoadRun (roundLoadCfg (some (.field field))
        (roundLoadPut words .live (data++roundLoadFieldToken field::remaining)))
      (roundLoadCfg (some (roundLoadFieldAfter field)) (roundLoadPut
        (roundLoadPrepend (roundLoadFieldEnd field) [roundLoadFieldToken field]
          (roundLoadPrepend (roundLoadFieldMore field) data.reverse words)) .live remaining))
      (data.length+1) := by
  induction data generalizing words with
  | nil =>
    rw [List.reverse_nil,roundLoadPrependEmpty _ (roundLoadMoreUnique field)]
    exact roundLoadOne (roundLoadReadLast field remaining words)
  | cons symbol data ih =>
    have one := roundLoadOne (roundLoadReadOne field symbol (data++roundLoadFieldToken field::remaining) words
      (noEnd symbol List.mem_cons_self))
    have tail := ih (roundLoadPrepend (roundLoadFieldMore field) [symbol] words)
      (fun other present => noEnd other (List.mem_cons_of_mem _ present))
    have all := roundLoadThen one tail
    rw [roundLoadPrependAppend _ (roundLoadMoreUnique field)] at all
    simpa only [List.reverse_cons,List.length_cons,List.cons_append,Nat.add_comm] using all

private theorem roundLoadInit (word : List RoundLoadSymbol) :
    initList steinerUnaryThinRoundingRowMachine word = roundLoadCfg (some (.field .factor)) {live := word} := by
  apply congrArg (fun stk : Fin 12 → List RoundLoadSymbol =>
    (⟨some (.field .factor),roundLoadInitial,stk⟩ : steinerUnaryThinRoundingRowMachine.Cfg))
  funext i
  simp [steinerUnaryThinRoundingRowMachine,roundLoadTapes]

private theorem roundLoadHalt (word : List RoundLoadSymbol) :
    haltList steinerUnaryThinRoundingRowMachine word = roundLoadCfg none {live := word} := by
  apply congrArg (fun stk : Fin 12 → List RoundLoadSymbol =>
    (⟨none,roundLoadInitial,stk⟩ : steinerUnaryThinRoundingRowMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def roundLoadHeld (factor sample : List RoundLoadSymbol) : RoundLoadWords :=
  {factor := factor.reverse,sample := sample.reverse}

private noncomputable def roundLoadMounted {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 12)
    (tag : StackMachineTag A RoundLoadSymbol L RoundLoadLabel R RoundLoadRegister)
    (returnTo : RoundLoadLabel) (held : RoundLoadWords) (c : Turing.TM2.Cfg (fun _ : Fin k => A) L R) :
    steinerUnaryThinRoundingRowMachine.Cfg :=
  StackIndexEmbedding.configuration slot (roundLoadTapes held) (tag.returningConfiguration returnTo c)

private noncomputable def roundLoadMountRun {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 12)
    (tag : StackMachineTag A RoundLoadSymbol L RoundLoadLabel R RoundLoadRegister)
    (returnTo : RoundLoadLabel) (held : RoundLoadWords)
    (base : L → StackMachineTag.Program (Fin k) A L R)
    (code : RoundLoadLabel → StackMachineTag.Program (Fin k) RoundLoadSymbol RoundLoadLabel RoundLoadRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, roundLoadProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => A) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    RoundLoadRun (roundLoadMounted slot tag returnTo held a) (roundLoadMounted slot tag returnTo held b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => A) L R} (step : TM2.step base c = some d) :
      steinerUnaryThinRoundingRowMachine.step (roundLoadMounted slot tag returnTo held c) =
        some (roundLoadMounted slot tag returnTo held d) := by
    have returned := tag.step_embedded_return returnTo tagged step
    have lifted := StackIndexEmbedding.step_on slot (base := code) (roundLoadTapes held) (tag.returningConfiguration returnTo c)
    rw [returned] at lifted
    rcases c with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lifted
      rw [← mounted l] at lifted
      exact lifted
  have trace := iterate_map_some (roundLoadMounted slot tag returnTo held) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem roundLoadHeldBelow (factor sample : List RoundLoadSymbol) (i : Fin 12) (below : i.val < 9) :
    roundLoadTapes (roundLoadHeld factor sample) i = [] := by
  have apart (j : Fin 12) (above : 9 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [roundLoadTapes,roundLoadHeld,apart 9 (by decide),apart 10 (by decide)]

private theorem roundLoadBoundary {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 12) (below : ∀ i, (slot i).val < 9)
    (tag : StackMachineTag A RoundLoadSymbol L RoundLoadLabel R RoundLoadRegister)
    (returnTo label : RoundLoadLabel) (factor sample : List RoundLoadSymbol)
    (port : Fin k) (hostPort : RoundLoadPort) (portEq : slot port = roundLoadSlot hostPort)
    (word : List A) (c : Turing.TM2.Cfg (fun _ : Fin k => A) L R)
    (atLabel : (tag.returningConfiguration returnTo c).l = some label)
    (atRegister : tag.writeRegister c.var = roundLoadInitial)
    (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    let held := roundLoadHeld factor sample
    roundLoadMounted slot tag returnTo held c =
      roundLoadCfg (some label) (roundLoadPut held hostPort (word.map tag.writeSymbol)) := by
  intro held
  have tapes : StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (roundLoadTapes held) =
      Function.update (roundLoadTapes held) (slot port) (word.map tag.writeSymbol) := by
    funext i
    by_cases used : ∃ j, slot j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · rw [ite_eq_right same,Function.update_of_ne (slot.injective.ne same),roundLoadHeldBelow factor sample _ (below j)]
        rfl
    · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (roundLoadTapes held)⟩ :
    steinerUnaryThinRoundingRowMachine.Cfg) = _
  rw [atLabel,atRegister,tapes,portEq,roundLoadTapeWrite]
  rfl

private def roundLoadPrepare (factor sample request : List RoundLoadSymbol)
    (factorSafe : ∀ s ∈ factor, s ≠ roundLoadMark) (sampleSafe : ∀ s ∈ sample, s ≠ roundLoadMark) :
    RoundLoadRun (initList steinerUnaryThinRoundingRowMachine (factor++roundLoadMark::(sample++roundLoadMark::request)))
      (roundLoadCfg (some roundLoadReadStart) {roundLoadHeld factor sample with live := request})
      (factor.length+sample.length+2) := by
  have first := roundLoadScan .factor factor (sample++roundLoadMark::request) {} factorSafe
  have second := roundLoadScan .sample sample request {factor := factor.reverse} sampleSafe
  simp only [roundLoadFieldToken,roundLoadFieldMore,roundLoadFieldEnd,roundLoadFieldAfter,roundLoadPrepend,
    roundLoadGet,roundLoadPut,List.foldl_cons,List.foldl_nil,List.append_nil] at first second
  rw [roundLoadInit]
  apply roundLoadWithin (roundLoadThen first second)
  omega

private noncomputable def roundLoadRunRead (factor sample : List RoundLoadSymbol) {input output : List (Option Bool)} {time : ℕ}
    (run : TM2OutputsInTime RoundLoadRead input (some output) time) :
    RoundLoadRun (roundLoadCfg (some roundLoadReadStart)
        {roundLoadHeld factor sample with live := input.map steinerGraphSeedWordSymbol})
      (roundLoadCfg (some .peel)
        {roundLoadHeld factor sample with live := output.map steinerGraphSeedWordSymbol}) time := by
  let held := roundLoadHeld factor sample
  have below (i : Fin 9) : (roundLoadSlots i).val < 9 := i.isLt
  have first := roundLoadBoundary roundLoadSlots below roundLoadReadTag .peel roundLoadReadStart
    factor sample 0 .live rfl input (initList RoundLoadRead input) rfl rfl (fun _ => rfl)
  have last := roundLoadBoundary roundLoadSlots below roundLoadReadTag .peel .peel
    factor sample 0 .live rfl output (haltList RoundLoadRead output) rfl rfl (fun _ => rfl)
  have lifted := roundLoadMountRun roundLoadSlots roundLoadReadTag .peel held RoundLoadRead.m
    roundLoadReadCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private theorem roundLoadPeelStep (words : RoundLoadWords) :
    steinerUnaryThinRoundingRowMachine.step (roundLoadCfg (some .peel) words) =
      some (roundLoadCfg (some (.move .archiveLoad)) {words with live := words.live.tail}) := by
  change some (⟨some (.move .archiveLoad),roundLoadInitial,
    Function.update (roundLoadTapes words) (roundLoadSlot .live) words.live.tail⟩ :
    steinerUnaryThinRoundingRowMachine.Cfg) = _
  rw [roundLoadTapeWrite]
  rfl

private theorem roundLoadEndSampleStep (words : RoundLoadWords) :
    steinerUnaryThinRoundingRowMachine.step (roundLoadCfg (some .loadEnd) words) =
      some (roundLoadCfg (some (.move .feedLoad)) {words with live := roundLoadEnd::words.live}) := by
  change some (⟨some (.move .feedLoad),roundLoadInitial,
    Function.update (roundLoadTapes words) (roundLoadSlot .live) (roundLoadEnd::words.live)⟩ :
    steinerUnaryThinRoundingRowMachine.Cfg) = _
  rw [roundLoadTapeWrite]
  rfl

private theorem roundLoadEndLoadStep (words : RoundLoadWords) :
    steinerUnaryThinRoundingRowMachine.step (roundLoadCfg (some .factorEnd) words) =
      some (roundLoadCfg (some (.move .feedFactor)) {words with live := roundLoadEnd::words.live}) := by
  change some (⟨some (.move .feedFactor),roundLoadInitial,
    Function.update (roundLoadTapes words) (roundLoadSlot .live) (roundLoadEnd::words.live)⟩ :
    steinerUnaryThinRoundingRowMachine.Cfg) = _
  rw [roundLoadTapeWrite]
  rfl

private def roundLoadFeed (factor sample result : List RoundLoadSymbol) :
    RoundLoadRun (roundLoadCfg (some .peel) {roundLoadHeld factor sample with live := result})
      (roundLoadCfg (some roundLoadTestStart) {live := factor++roundLoadEnd::(result.tail++roundLoadEnd::sample)})
      (factor.length+sample.length+2*result.tail.length+7) := by
  let saved := roundLoadHeld factor sample
  let L := result.tail
  have peel := roundLoadOne (roundLoadPeelStep {saved with live := result})
  have park := roundLoadMove .archiveLoad L saved
  have feedSample := roundLoadMove .feedSample sample.reverse {factor := factor.reverse,load := L.reverse}
  have endSample := roundLoadOne (roundLoadEndSampleStep {factor := factor.reverse,load := L.reverse,live := sample})
  have feedLoad := roundLoadMove .feedLoad L.reverse {factor := factor.reverse,live := roundLoadEnd::sample}
  have endLoad := roundLoadOne (roundLoadEndLoadStep {factor := factor.reverse,live := L++roundLoadEnd::sample})
  have feedFactor := roundLoadMove .feedFactor factor.reverse {live := roundLoadEnd::(L++roundLoadEnd::sample)}
  simp only [saved,roundLoadHeld,roundLoadSource,roundLoadDestination,roundLoadAfter,roundLoadPut,roundLoadGet,
    roundLoadPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse]
    at park feedSample feedLoad feedFactor
  have first := roundLoadThen (roundLoadThen peel park) feedSample
  have second := roundLoadThen (roundLoadThen endSample feedLoad) endLoad
  apply roundLoadWithin (roundLoadThen (roundLoadThen first second) feedFactor)
  simp only [L]
  omega

private noncomputable def roundLoadRunTest {input output : List (Option Bool)} {time : ℕ}
    (run : TM2OutputsInTime RoundLoadTest input (some output) time) :
    RoundLoadRun (roundLoadCfg (some roundLoadTestStart) {live := input.map steinerGraphSeedWordSymbol})
      (haltList steinerUnaryThinRoundingRowMachine (output.map steinerGraphSeedWordSymbol)) (time+1) := by
  have below (i : Fin 9) : (roundLoadSlots i).val < 9 := i.isLt
  have first := roundLoadBoundary roundLoadSlots below roundLoadTestTag .finish roundLoadTestStart
    [] [] 0 .live rfl input (initList RoundLoadTest input) rfl rfl (fun _ => rfl)
  have last := roundLoadBoundary roundLoadSlots below roundLoadTestTag .finish .finish
    [] [] 0 .live rfl output (haltList RoundLoadTest output) rfl rfl (fun _ => rfl)
  have lifted := roundLoadMountRun roundLoadSlots roundLoadTestTag .finish (roundLoadHeld [] []) RoundLoadTest.m
    roundLoadTestCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  rw [roundLoadHalt]
  exact roundLoadThen lifted (roundLoadOne rfl)

private theorem roundLoadEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- Both child calls fit within the input size and the extra scans are linear. -/
noncomputable def steinerUnaryThinRoundingRowTime (size : ℕ) : ℕ :=
  steinerUnaryLoadAddressMachine_polytime.time.eval size+
    steinerBinaryThinRoundingTestMachine_polytime.time.eval size+2*size+10

/-- Read the exact row-major payload and decide the reference rounding flag. -/
noncomputable def steinerUnaryThinRoundingRowMachine_run (cells : List (List Bool)) (base row column : ℕ)
    (sample factor : List Bool) :
    let input := encodeSteinerUnaryThinRoundingRow cells base row column sample factor
    TM2OutputsInTime steinerUnaryThinRoundingRowMachine input
      (some (steinerUnaryThinRoundingRowAnswer cells base row column sample factor)) (steinerUnaryThinRoundingRowTime input.length) := by
  let I := encodeSteinerUnaryThinRoundingRow cells base row column sample factor
  let X := I.length
  let F := roundLoadDigits factor
  let S := roundLoadDigits sample
  let R := encodeSteinerUnaryLoadAddress cells base row column
  let W := steinerUnaryLoadAddressAnswer cells base row column
  let L := thinRoundingRowLoad cells base row column
  let T := encodeSteinerBinaryThinRoundingTest sample factor L
  let O := steinerBinaryThinRoundingTestAnswer sample factor L
  let p := steinerUnaryLoadAddressMachine_polytime.time
  let q := steinerBinaryThinRoundingTestMachine_polytime.time
  have frame : X = factor.length+sample.length+R.length+2 := by
    change (F++roundLoadMark::(S++roundLoadMark::R.map steinerGraphSeedWordSymbol)).length = _
    simp only [F,S,roundLoadDigits,List.length_append,List.length_cons,List.length_map]
    omega
  have loadFits : L.length ≤ R.length := by
    apply (roundLoadWordLength cells base row column).trans
    change _ ≤ ((encodeSteinerUnaryFactorProduct [base,row]).map some++
      none::(List.replicate column (some true)++none::encodeSteinerUnaryBitCells cells)).length
    simp only [List.length_append,List.length_cons,List.length_map]
    omega
  have readFits : R.length ≤ X := by omega
  have readEval := roundLoadEvalMono p readFits
  change p.eval R.length ≤ p.eval X at readEval
  have testSize : T.length = factor.length+L.length+sample.length+2 := by
    change (factor.map some++none::(L.map some++none::sample.map some)).length = _
    simp only [List.length_append,List.length_cons,List.length_map]
    omega
  have testFits : T.length ≤ X := by omega
  have testEval := roundLoadEvalMono q testFits
  change q.eval T.length ≤ q.eval X at testEval
  have prepare := roundLoadPrepare F S (R.map steinerGraphSeedWordSymbol)
    (roundLoadDigitsSafe factor) (roundLoadDigitsSafe sample)
  have read := steinerUnaryLoadAddressMachine_polytime.outputsFun (cells,base,row,column)
  change TM2OutputsInTime RoundLoadRead (R.map id) (some (W.map id)) (p.eval R.length) at read
  simp only [List.map_id] at read
  have query := roundLoadRunRead F S read
  have feed := roundLoadFeed F S (W.map steinerGraphSeedWordSymbol)
  have data := roundLoadPeeled cells base row column
  change (W.map steinerGraphSeedWordSymbol).tail = roundLoadDigits L at data
  rw [data] at feed
  have testFrame : T.map steinerGraphSeedWordSymbol = F++roundLoadEnd::(roundLoadDigits L++roundLoadEnd::S) := by
    change (factor.map some++none::(L.map some++none::sample.map some)).map steinerGraphSeedWordSymbol = _
    simp only [F,S,roundLoadDigits,roundLoadEnd,List.map_append,List.map_cons,List.map_map]
  rw [← testFrame] at feed
  have test := steinerBinaryThinRoundingTestMachine_polytime.outputsFun (sample,factor,L)
  change TM2OutputsInTime RoundLoadTest (T.map id) (some (O.map id)) (q.eval T.length) at test
  simp only [List.map_id] at test
  have finish := roundLoadRunTest test
  change TM2OutputsInTime steinerUnaryThinRoundingRowMachine I (some (O.map steinerGraphSeedWordSymbol))
    (steinerUnaryThinRoundingRowTime X)
  apply roundLoadWithin (roundLoadThen (roundLoadThen (roundLoadThen prepare query) feed) finish)
  simp only [F,S,roundLoadDigits,List.length_map,steinerUnaryThinRoundingRowTime]
  change factor.length+sample.length+2+p.eval R.length+(factor.length+sample.length+2*L.length+7)+(q.eval T.length+1) ≤
    p.eval X+q.eval X+2*X+10
  omega

/-- The load address and threshold comparison have a uniform transition polynomial. -/
noncomputable def steinerUnaryThinRoundingRowMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : List (List Bool) × ℕ × ℕ × ℕ × List Bool × List Bool =>
        match input with
        | (cells,base,row,column,sample,factor) => encodeSteinerUnaryThinRoundingRow cells base row column sample factor)
      id (fun input => match input with
        | (cells,base,row,column,sample,factor) => steinerUnaryThinRoundingRowAnswer cells base row column sample factor) where
  tm := steinerUnaryThinRoundingRowMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryLoadAddressMachine_polytime.time+steinerBinaryThinRoundingTestMachine_polytime.time+
    Polynomial.C 2*Polynomial.X+Polynomial.C 10
  outputsFun input := by
    rcases input with ⟨cells,base,row,column,sample,factor⟩
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,steinerUnaryThinRoundingRowTime] using
      steinerUnaryThinRoundingRowMachine_run cells base row column sample factor

end OnlineReachabilityPreservers
