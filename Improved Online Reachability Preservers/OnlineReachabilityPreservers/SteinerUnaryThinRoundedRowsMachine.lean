import OnlineReachabilityPreservers.SteinerThinBitScanWork
import OnlineReachabilityPreservers.SteinerUnaryThinRoundingPacketMachine

/-! Scan the supplied samples in order, reusing the same loads and rounding factor. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RoundRowsSymbol := SteinerGraphSeedStartSymbol
private def roundRowsMark : RoundRowsSymbol := Sum.inl ()
private def roundRowsDivider : RoundRowsSymbol := Sum.inr (Sum.inl true)
private def roundRowsData {n : ℕ} (row : BinaryThinThresholdRow n) : List RoundRowsSymbol :=
  encodeSteinerUnaryCutRowStream [row.arc]++row.sample.map (steinerGraphSeedWordSymbol ∘ some)

private theorem roundRowsRecord {n : ℕ} (row : BinaryThinThresholdRow n) :
    encodeSteinerUnaryThinRoundingSample row.arc row.sample = roundRowsData row++[roundRowsMark] := by
  change encodeSteinerUnaryCutRowStream [row.arc]++(row.sample.map (steinerGraphSeedWordSymbol ∘ some)++[roundRowsMark]) = _
  simp only [roundRowsData,List.append_assoc]

private theorem roundRowsRecordSafe {n : ℕ} (row : BinaryThinThresholdRow n) :
    ∀ s ∈ roundRowsData row, s ≠ roundRowsMark := by
  intro s present
  rcases List.mem_append.mp present with atKey | atSample
  · obtain ⟨bit,_,rfl⟩ := List.mem_map.mp atKey
    intro equal
    cases equal
  · obtain ⟨bit,_,rfl⟩ := List.mem_map.mp atSample
    intro equal
    cases equal

/-- All sample records use their original two endpoint words and sample bits. -/
def encodeSteinerUnaryThinRoundingSampleStream {n : ℕ} (rows : List (BinaryThinThresholdRow n)) :
    List RoundRowsSymbol :=
  rows.flatMap fun row => encodeSteinerUnaryThinRoundingSample row.arc row.sample

/-- The ordered samples precede one copy of the shared rounding state. -/
def encodeSteinerUnaryThinRoundedRows {n : ℕ} (rows : List (BinaryThinThresholdRow n))
    (factor : List Bool) (cells : List (List Bool)) : List RoundRowsSymbol :=
  encodeSteinerUnaryThinRoundingSampleStream rows++roundRowsDivider::encodeSteinerUnaryThinRoundingShared n factor cells

/-- Preserve the supplied order and every occurrence whose sample qualifies. -/
def steinerThinRoundedSampleArcs {n : ℕ} (rows : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (cells : List (List Bool)) : List (Fin n × Fin n) :=
  (rows.filter (fun row => steinerThinRoundingRowDecision cells n row.arc.1.val row.arc.2.val row.sample factor)).map
    BinaryThinThresholdRow.arc

/-- The native row decisions give the exact metered ordered arc list. -/
theorem steinerThinRoundedSampleArcs_binary {n : ℕ} (rows : List (BinaryThinThresholdRow n)) (base factor : List Bool)
    (cells : List (List Bool)) (size : binaryWordValue base = n)
    (labels : ∀ row ∈ rows, binaryWordValue row.labels.1 = row.arc.1.val ∧ binaryWordValue row.labels.2 = row.arc.2.val) :
    (roundBinaryThinThresholdRowsWithWork base factor cells rows).1 = steinerThinRoundedSampleArcs rows factor cells := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have numeric := labels row List.mem_cons_self
    have flag := steinerThinRoundingRowDecision_binary cells base row.labels.1 row.labels.2 row.sample factor
    rw [size,numeric.1,numeric.2] at flag
    have tail := ih (fun item present => labels item (List.mem_cons_of_mem _ present))
    change (if (thinThresholdTestWithBinaryWork row.sample factor
        ((thinLoadAccessWithBinaryWork cells base row.labels.1 row.labels.2 none).1.1.getD [])).1
      then row.arc::(roundBinaryThinThresholdRowsWithWork base factor cells rest).1
      else (roundBinaryThinThresholdRowsWithWork base factor cells rest).1) = _
    rw [← flag,tail]
    unfold steinerThinRoundedSampleArcs
    rw [List.filter_cons]
    split <;> rfl

/-- A correctly decoded current table gives the reference rounded arc selection. -/
theorem steinerThinRoundedSampleArcs_value {n width : ℕ} (rows : List (BinaryThinThresholdRow n))
    (factor : List Bool) (cells : List (List Bool)) (table : FinThinLoadTable n)
    (encoded : EncodesThinLoadTable table cells width) :
    steinerThinRoundedSampleArcs rows factor cells =
      (rows.filter (fun row => decide (binaryWordValue row.sample < binaryWordValue factor*2^(table.read row.arc)))).map
        BinaryThinThresholdRow.arc := by
  unfold steinerThinRoundedSampleArcs
  apply congrArg (List.map BinaryThinThresholdRow.arc)
  apply congrArg (fun pred => rows.filter pred)
  funext row
  exact steinerThinRoundingRowDecision_value table cells row.arc row.sample factor encoded

def steinerUnaryThinRoundedRowsAnswer {n : ℕ} (rows : List (BinaryThinThresholdRow n))
    (factor : List Bool) (cells : List (List Bool)) : List RoundRowsSymbol :=
  rows.flatMap fun row => steinerUnaryThinRoundingPacketAnswer row.arc row.sample factor cells

private theorem roundRowsArcCons {n : ℕ} (arc : Fin n × Fin n) (rest : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (arc::rest) = encodeSteinerUnaryCutRowStream [arc]++encodeSteinerUnaryCutRowStream rest := by
  unfold encodeSteinerUnaryCutRowStream
  change (encodeSteinerUnaryArcRows ([steinerUnaryArcValues arc]++rest.map steinerUnaryArcValues)).map
    steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_append,List.map_append]
  rfl

/-- The streamed answer is exactly the ordered arc encoding of the selected rows. -/
theorem steinerUnaryThinRoundedRowsAnswer_arcs {n : ℕ} (rows : List (BinaryThinThresholdRow n))
    (factor : List Bool) (cells : List (List Bool)) :
    steinerUnaryThinRoundedRowsAnswer rows factor cells = encodeSteinerUnaryCutRowStream (steinerThinRoundedSampleArcs rows factor cells) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have tail : rows.flatMap (fun row => steinerUnaryThinRoundingPacketAnswer row.arc row.sample factor cells) =
        encodeSteinerUnaryCutRowStream (steinerThinRoundedSampleArcs rows factor cells) := ih
    unfold steinerUnaryThinRoundedRowsAnswer steinerThinRoundedSampleArcs
    rw [List.flatMap_cons,steinerUnaryThinRoundingPacketAnswer,List.filter_cons]
    cases steinerThinRoundingRowDecision cells n row.arc.1.val row.arc.2.val row.sample factor with
    | false =>
      simp only [Bool.false_eq_true,ite_false,List.nil_append]
      exact tail
    | true =>
      simp only [ite_true,List.map_cons]
      exact (congrArg (fun suffix => encodeSteinerUnaryCutRowStream [row.arc]++suffix) tail).trans
        (roundRowsArcCons row.arc _).symm

private theorem roundRowsStreamSafe {n : ℕ} (rows : List (BinaryThinThresholdRow n)) :
    ∀ s ∈ encodeSteinerUnaryThinRoundingSampleStream rows, s ≠ roundRowsDivider := by
  intro s present
  obtain ⟨row,_,found⟩ := List.mem_flatMap.mp present
  rw [roundRowsRecord] at found
  rcases List.mem_append.mp found with data | marker
  · rcases List.mem_append.mp data with inKey | inSample
    · obtain ⟨bit,_,rfl⟩ := List.mem_map.mp inKey
      intro equal
      cases equal
    · obtain ⟨bit,_,rfl⟩ := List.mem_map.mp inSample
      intro equal
      cases equal
  · have exactSymbol := List.mem_singleton.mp marker
    rw [exactSymbol]
    decide

private theorem roundRowsStreamCount {n : ℕ} (rows : List (BinaryThinThresholdRow n)) :
    rows.length ≤ (encodeSteinerUnaryThinRoundingSampleStream rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rows ih =>
    change rows.length+1 ≤ (encodeSteinerUnaryThinRoundingSample row.arc row.sample++
      encodeSteinerUnaryThinRoundingSampleStream rows).length
    rw [roundRowsRecord]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

private abbrev RoundRowsChild := steinerUnaryThinRoundingPacketMachine
private instance : Fintype RoundRowsChild.Λ := RoundRowsChild.ΛFin
private instance : Fintype RoundRowsChild.σ := RoundRowsChild.σFin

private inductive RoundRowsMove where
  | parkShared | feedKeys | copyShared | restoreShared | feedCurrent | saveRow | dropShared | finish
  deriving DecidableEq

private instance : Fintype RoundRowsMove where
  elems := {.parkShared,.feedKeys,.copyShared,.restoreShared,.feedCurrent,.saveRow,.dropShared,.finish}
  complete := by intro part; cases part <;> simp

private inductive RoundRowsField where
  | samples | record
  deriving DecidableEq

private instance : Fintype RoundRowsField where
  elems := {.samples,.record}
  complete := by intro f; cases f <;> simp

private inductive RoundRowsLabel where
  | field (field : RoundRowsField) | move (part : RoundRowsMove) | child (label : RoundRowsChild.Λ)
  deriving Fintype

private inductive RoundRowsPort where
  | live | pending | shared | copy | current | output | answer
  deriving DecidableEq

private def roundRowsSlot : RoundRowsPort → Fin 25
  | .live => 0
  | .pending => 19
  | .shared => 20
  | .copy => 21
  | .current => 22
  | .output => 23
  | .answer => 24

private abbrev RoundRowsRegister := Option RoundRowsSymbol × RoundRowsChild.σ
private abbrev RoundRowsCode := StackMachineTag.Program (Fin 25) RoundRowsSymbol RoundRowsLabel RoundRowsRegister

private def roundRowsInitial : RoundRowsRegister := (none,RoundRowsChild.initialState)
private def roundRowsNext (label : RoundRowsLabel) : RoundRowsCode := load (fun _ => roundRowsInitial) (goto fun _ => label)
private def roundRowsStop : RoundRowsCode := load (fun _ => roundRowsInitial) halt
private def roundRowsPop (port : RoundRowsPort) (rest : RoundRowsCode) : RoundRowsCode :=
  pop (roundRowsSlot port) (fun _ word => (word,RoundRowsChild.initialState)) rest
private def roundRowsKeep (ports : List RoundRowsPort) (rest : RoundRowsCode) : RoundRowsCode :=
  ports.foldr (fun port code => push (roundRowsSlot port) (fun r => r.1.getD roundRowsMark) code) rest

private def roundRowsFieldSource : RoundRowsField → RoundRowsPort
  | .samples => .live
  | .record => .pending
private def roundRowsFieldMore (_ : RoundRowsField) : List RoundRowsPort := [.current]
private def roundRowsFieldEnd : RoundRowsField → List RoundRowsPort
  | .samples => []
  | .record => [.current]
private def roundRowsFieldToken : RoundRowsField → RoundRowsSymbol
  | .samples => roundRowsDivider
  | .record => roundRowsMark
private def roundRowsFieldAfter : RoundRowsField → RoundRowsLabel
  | .samples => .move .parkShared
  | .record => .move .copyShared

private def roundRowsSource : RoundRowsMove → RoundRowsPort
  | .parkShared | .saveRow => .live
  | .feedKeys | .feedCurrent => .current
  | .copyShared | .dropShared => .shared
  | .restoreShared => .copy
  | .finish => .output

private def roundRowsDestination : RoundRowsMove → List RoundRowsPort
  | .parkShared | .restoreShared => [.shared]
  | .feedKeys => [.pending]
  | .copyShared => [.live,.copy]
  | .feedCurrent => [.live]
  | .saveRow => [.output]
  | .dropShared => []
  | .finish => [.answer]

private def roundRowsChildStart : RoundRowsLabel := .child RoundRowsChild.main
private def roundRowsAfter : RoundRowsMove → Option RoundRowsLabel
  | .parkShared => some (.move .feedKeys)
  | .feedKeys | .saveRow => some (.field .record)
  | .copyShared => some (.move .restoreShared)
  | .restoreShared => some (.move .feedCurrent)
  | .feedCurrent => some roundRowsChildStart
  | .dropShared => some (.move .finish)
  | .finish => none

private def roundRowsChildTag :
    StackMachineTag RoundRowsSymbol RoundRowsSymbol RoundRowsChild.Λ RoundRowsLabel RoundRowsChild.σ RoundRowsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundRowsChildSlots : Fin 19 ↪ Fin 25 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 25 → ℕ) same)

private def roundRowsChildCode : RoundRowsLabel →
    StackMachineTag.Program (Fin 19) RoundRowsSymbol RoundRowsLabel RoundRowsRegister
  | .child label => roundRowsChildTag.returningStatement (.move .saveRow) (RoundRowsChild.m label)
  | _ => halt

private def roundRowsProgram : RoundRowsLabel → RoundRowsCode
  | .field field => roundRowsPop (roundRowsFieldSource field) <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some (roundRowsFieldToken field)))
          (roundRowsKeep (roundRowsFieldEnd field) (roundRowsNext (roundRowsFieldAfter field)))
          (roundRowsKeep (roundRowsFieldMore field) (roundRowsNext (.field field))))
        (roundRowsNext (.move .dropShared))
  | .move part => roundRowsPop (roundRowsSource part) <|
      branch (fun r => r.1.isSome)
        (roundRowsKeep (roundRowsDestination part) (roundRowsNext (.move part)))
        ((roundRowsAfter part).elim roundRowsStop roundRowsNext)
  | .child label => StackIndexEmbedding.statement roundRowsChildSlots (roundRowsChildCode (.child label))

/-- Reuse the shared rounding state and append each accepted key in order. -/
abbrev steinerUnaryThinRoundedRowsMachine : FinTM2 where
  K := Fin 25
  k₀ := 0
  k₁ := 24
  Γ _ := RoundRowsSymbol
  Λ := RoundRowsLabel
  main := .field .samples
  σ := RoundRowsRegister
  initialState := roundRowsInitial
  m := roundRowsProgram

@[ext]
private structure RoundRowsWords where
  live : List RoundRowsSymbol := []
  pending : List RoundRowsSymbol := []
  shared : List RoundRowsSymbol := []
  copy : List RoundRowsSymbol := []
  current : List RoundRowsSymbol := []
  output : List RoundRowsSymbol := []
  answer : List RoundRowsSymbol := []

private def roundRowsGet (words : RoundRowsWords) : RoundRowsPort → List RoundRowsSymbol
  | .live => words.live
  | .pending => words.pending
  | .shared => words.shared
  | .copy => words.copy
  | .current => words.current
  | .output => words.output
  | .answer => words.answer

private def roundRowsPut (words : RoundRowsWords) (port : RoundRowsPort) (word : List RoundRowsSymbol) : RoundRowsWords :=
  match port with
  | .live => {words with live := word}
  | .pending => {words with pending := word}
  | .shared => {words with shared := word}
  | .copy => {words with copy := word}
  | .current => {words with current := word}
  | .output => {words with output := word}
  | .answer => {words with answer := word}

private def roundRowsTapes (words : RoundRowsWords) (i : Fin 25) : List RoundRowsSymbol :=
  if i = 0 then words.live else if i = 19 then words.pending
  else if i = 20 then words.shared else if i = 21 then words.copy else if i = 22 then words.current
  else if i = 23 then words.output else if i = 24 then words.answer else []

private def roundRowsCfg (label : Option RoundRowsLabel) (words : RoundRowsWords) : steinerUnaryThinRoundedRowsMachine.Cfg :=
  ⟨label,roundRowsInitial,roundRowsTapes words⟩

private abbrev RoundRowsRun (a b : steinerUnaryThinRoundedRowsMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinRoundedRowsMachine.step a (some b) time

private def roundRowsOne {a b : steinerUnaryThinRoundedRowsMachine.Cfg}
    (step : steinerUnaryThinRoundedRowsMachine.step a = some b) : RoundRowsRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def roundRowsThen {a b c : steinerUnaryThinRoundedRowsMachine.Cfg} {x y : ℕ}
    (first : RoundRowsRun a b x) (second : RoundRowsRun b c y) : RoundRowsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def roundRowsWithin {a b : steinerUnaryThinRoundedRowsMachine.Cfg} {x y : ℕ}
    (run : RoundRowsRun a b x) (fits : x ≤ y) : RoundRowsRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem roundRowsTapeRead (words : RoundRowsWords) (port : RoundRowsPort) :
    roundRowsTapes words (roundRowsSlot port) = roundRowsGet words port := by
  cases port <;> rfl

private theorem roundRowsTapeWrite (words : RoundRowsWords) (port : RoundRowsPort) (data : List RoundRowsSymbol) :
    Function.update (roundRowsTapes words) (roundRowsSlot port) data =
      roundRowsTapes (roundRowsPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem roundRowsGetPut (words : RoundRowsWords) (port read : RoundRowsPort) (data : List RoundRowsSymbol) :
    roundRowsGet (roundRowsPut words port data) read = if read = port then data else roundRowsGet words read := by
  cases port <;> cases read <;> rfl

private theorem roundRowsPutPut (words : RoundRowsWords) (port : RoundRowsPort)
    (first second : List RoundRowsSymbol) :
    roundRowsPut (roundRowsPut words port first) port second = roundRowsPut words port second := by
  cases port <;> rfl

private theorem roundRowsWordsEq {a b : RoundRowsWords} (equal : ∀ port, roundRowsGet a port = roundRowsGet b port) :
    a = b :=
  RoundRowsWords.ext
    (equal .live) (equal .pending) (equal .shared) (equal .copy) (equal .current) (equal .output) (equal .answer)

private def roundRowsPrepend (ports : List RoundRowsPort) (data : List RoundRowsSymbol)
    (words : RoundRowsWords) : RoundRowsWords :=
  ports.foldl (fun ws port => roundRowsPut ws port (data++roundRowsGet ws port)) words

private theorem roundRowsPrependRead (ports : List RoundRowsPort) (unique : ports.Nodup)
    (data : List RoundRowsSymbol) (words : RoundRowsWords) (port : RoundRowsPort) :
    roundRowsGet (roundRowsPrepend ports data words) port =
      if port ∈ ports then data++roundRowsGet words port else roundRowsGet words port := by
  induction ports generalizing words with
  | nil => simp [roundRowsPrepend]
  | cons first rest ih =>
    let next := roundRowsPut words first (data++roundRowsGet words first)
    have separate := List.nodup_cons.mp unique
    change roundRowsGet (roundRowsPrepend rest data next) port =
      if port ∈ first::rest then data++roundRowsGet words port else roundRowsGet words port
    rw [ih separate.2,roundRowsGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem roundRowsPrependEmpty (ports : List RoundRowsPort) (unique : ports.Nodup) (words : RoundRowsWords) :
    roundRowsPrepend ports [] words = words := by
  apply roundRowsWordsEq
  intro port
  simp only [roundRowsPrependRead ports unique,List.nil_append,ite_self]

private theorem roundRowsPrependAppend (ports : List RoundRowsPort) (unique : ports.Nodup)
    (first second : List RoundRowsSymbol) (words : RoundRowsWords) :
    roundRowsPrepend ports first (roundRowsPrepend ports second words) = roundRowsPrepend ports (first++second) words := by
  apply roundRowsWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [roundRowsPrependRead ports unique,present,List.append_assoc]

private theorem roundRowsPrependWrite (ports : List RoundRowsPort) (unique : ports.Nodup)
    (part : RoundRowsPort) (apart : part ∉ ports) (prefixWord data : List RoundRowsSymbol) (words : RoundRowsWords) :
    roundRowsPrepend ports prefixWord (roundRowsPut words part data) =
      roundRowsPut (roundRowsPrepend ports prefixWord words) part data := by
  apply roundRowsWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [roundRowsPrependRead ports unique,roundRowsGetPut,apart]
  · simp [roundRowsPrependRead ports unique,roundRowsGetPut,same]

private theorem roundRowsKeepStepAux (ports : List RoundRowsPort) (symbol : RoundRowsSymbol)
    (rest : RoundRowsCode) (words : RoundRowsWords) :
    TM2.stepAux (roundRowsKeep ports rest)
        (some symbol,RoundRowsChild.initialState)
        (roundRowsTapes words) =
      TM2.stepAux rest
        (some symbol,RoundRowsChild.initialState)
        (roundRowsTapes (roundRowsPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (roundRowsKeep ports rest) _ (Function.update (roundRowsTapes words) (roundRowsSlot port)
        (symbol::roundRowsTapes words (roundRowsSlot port))) = _
    rw [roundRowsTapeRead,roundRowsTapeWrite]
    exact ih _

private theorem roundRowsMoveUnique (part : RoundRowsMove) : (roundRowsDestination part).Nodup := by
  cases part <;> decide +revert

private theorem roundRowsMoveApart (part : RoundRowsMove) : roundRowsSource part ∉ roundRowsDestination part := by
  cases part <;> decide +revert

private theorem roundRowsMoveOne (part : RoundRowsMove) (symbol : RoundRowsSymbol) (tail : List RoundRowsSymbol)
    (words : RoundRowsWords) :
    steinerUnaryThinRoundedRowsMachine.step
      (roundRowsCfg (some (.move part)) (roundRowsPut words (roundRowsSource part) (symbol::tail))) =
      some (roundRowsCfg (some (.move part))
        (roundRowsPut (roundRowsPrepend (roundRowsDestination part) [symbol] words) (roundRowsSource part) tail)) := by
  change some (TM2.stepAux (roundRowsProgram (.move part)) roundRowsInitial
    (roundRowsTapes (roundRowsPut words (roundRowsSource part) (symbol::tail)))) = _
  simp only [roundRowsProgram,roundRowsPop,TM2.stepAux,roundRowsTapeRead,roundRowsGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,roundRowsTapeWrite,roundRowsPutPut]
  rw [roundRowsKeepStepAux,roundRowsPrependWrite _ (roundRowsMoveUnique part) _ (roundRowsMoveApart part)]
  rfl

private theorem roundRowsMoveLast (part : RoundRowsMove) (words : RoundRowsWords) :
    steinerUnaryThinRoundedRowsMachine.step
      (roundRowsCfg (some (.move part)) (roundRowsPut words (roundRowsSource part) [])) =
      some (roundRowsCfg (roundRowsAfter part) (roundRowsPut words (roundRowsSource part) [])) := by
  change some (TM2.stepAux (roundRowsProgram (.move part)) roundRowsInitial
    (roundRowsTapes (roundRowsPut words (roundRowsSource part) []))) = _
  simp only [roundRowsProgram,roundRowsPop,TM2.stepAux,roundRowsTapeRead,roundRowsGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,roundRowsTapeWrite,roundRowsPutPut]
  cases roundRowsAfter part <;> rfl

private def roundRowsMove (part : RoundRowsMove) (word : List RoundRowsSymbol) (words : RoundRowsWords) :
    RoundRowsRun (roundRowsCfg (some (.move part)) (roundRowsPut words (roundRowsSource part) word))
      (roundRowsCfg (roundRowsAfter part) (roundRowsPut
        (roundRowsPrepend (roundRowsDestination part) word.reverse words) (roundRowsSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,roundRowsPrependEmpty _ (roundRowsMoveUnique part)]
    exact roundRowsOne (roundRowsMoveLast part words)
  | cons symbol word ih =>
    have first := roundRowsOne (roundRowsMoveOne part symbol word words)
    have all := roundRowsThen first (ih (roundRowsPrepend (roundRowsDestination part) [symbol] words))
    rw [roundRowsPrependAppend _ (roundRowsMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem roundRowsMoreUnique (field : RoundRowsField) : (roundRowsFieldMore field).Nodup := by
  cases field <;> decide

private theorem roundRowsEndUnique (field : RoundRowsField) : (roundRowsFieldEnd field).Nodup := by
  cases field <;> decide

private theorem roundRowsMoreApart (field : RoundRowsField) : roundRowsFieldSource field ∉ roundRowsFieldMore field := by
  cases field <;> decide

private theorem roundRowsEndApart (field : RoundRowsField) : roundRowsFieldSource field ∉ roundRowsFieldEnd field := by
  cases field <;> decide

private theorem roundRowsReadOne (field : RoundRowsField) (symbol : RoundRowsSymbol) (remaining : List RoundRowsSymbol)
    (words : RoundRowsWords) (different : symbol ≠ roundRowsFieldToken field) :
    steinerUnaryThinRoundedRowsMachine.step
      (roundRowsCfg (some (.field field)) (roundRowsPut words (roundRowsFieldSource field) (symbol::remaining))) =
      some (roundRowsCfg (some (.field field))
        (roundRowsPut (roundRowsPrepend (roundRowsFieldMore field) [symbol] words) (roundRowsFieldSource field) remaining)) := by
  change some (TM2.stepAux (roundRowsProgram (.field field)) roundRowsInitial (roundRowsTapes
    (roundRowsPut words (roundRowsFieldSource field) (symbol::remaining)))) = _
  simp only [roundRowsProgram,roundRowsPop,TM2.stepAux,roundRowsTapeRead,roundRowsGetPut,ite_true,roundRowsTapeWrite,
    roundRowsPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
    Option.some.injEq,different,decide_false,Bool.cond_false]
  rw [roundRowsKeepStepAux,roundRowsPrependWrite _ (roundRowsMoreUnique field) _ (roundRowsMoreApart field)]
  rfl

private theorem roundRowsReadLast (field : RoundRowsField) (remaining : List RoundRowsSymbol) (words : RoundRowsWords) :
    steinerUnaryThinRoundedRowsMachine.step (roundRowsCfg (some (.field field))
      (roundRowsPut words (roundRowsFieldSource field) (roundRowsFieldToken field::remaining))) =
      some (roundRowsCfg (some (roundRowsFieldAfter field))
        (roundRowsPut (roundRowsPrepend (roundRowsFieldEnd field) [roundRowsFieldToken field] words)
          (roundRowsFieldSource field) remaining)) := by
  change some (TM2.stepAux (roundRowsProgram (.field field)) roundRowsInitial (roundRowsTapes
    (roundRowsPut words (roundRowsFieldSource field) (roundRowsFieldToken field::remaining)))) = _
  simp only [roundRowsProgram,roundRowsPop,TM2.stepAux,roundRowsTapeRead,roundRowsGetPut,ite_true,roundRowsTapeWrite,
    roundRowsPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,decide_true,Bool.cond_true]
  rw [roundRowsKeepStepAux,roundRowsPrependWrite _ (roundRowsEndUnique field) _ (roundRowsEndApart field)]
  rfl

private def roundRowsScan (field : RoundRowsField) (data remaining : List RoundRowsSymbol) (words : RoundRowsWords)
    (noEnd : ∀ s ∈ data, s ≠ roundRowsFieldToken field) :
    RoundRowsRun (roundRowsCfg (some (.field field))
        (roundRowsPut words (roundRowsFieldSource field) (data++roundRowsFieldToken field::remaining)))
      (roundRowsCfg (some (roundRowsFieldAfter field)) (roundRowsPut
        (roundRowsPrepend (roundRowsFieldEnd field) [roundRowsFieldToken field]
          (roundRowsPrepend (roundRowsFieldMore field) data.reverse words)) (roundRowsFieldSource field) remaining))
      (data.length+1) := by
  induction data generalizing words with
  | nil =>
    rw [List.reverse_nil,roundRowsPrependEmpty _ (roundRowsMoreUnique field)]
    exact roundRowsOne (roundRowsReadLast field remaining words)
  | cons symbol data ih =>
    have one := roundRowsOne (roundRowsReadOne field symbol (data++roundRowsFieldToken field::remaining) words
      (noEnd symbol List.mem_cons_self))
    have tail := ih (roundRowsPrepend (roundRowsFieldMore field) [symbol] words)
      (fun other present => noEnd other (List.mem_cons_of_mem _ present))
    have all := roundRowsThen one tail
    rw [roundRowsPrependAppend _ (roundRowsMoreUnique field)] at all
    simpa only [List.reverse_cons,List.length_cons,List.cons_append,Nat.add_comm] using all

private theorem roundRowsInit (word : List RoundRowsSymbol) :
    initList steinerUnaryThinRoundedRowsMachine word = roundRowsCfg (some (.field .samples)) {live := word} := by
  apply congrArg (fun stk : Fin 25 → List RoundRowsSymbol =>
    (⟨some (.field .samples),roundRowsInitial,stk⟩ : steinerUnaryThinRoundedRowsMachine.Cfg))
  funext i
  simp [steinerUnaryThinRoundedRowsMachine,roundRowsTapes]

private theorem roundRowsHalt (word : List RoundRowsSymbol) :
    haltList steinerUnaryThinRoundedRowsMachine word = roundRowsCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 25 → List RoundRowsSymbol =>
    (⟨none,roundRowsInitial,stk⟩ : steinerUnaryThinRoundedRowsMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def roundRowsReady (pending shared output : List RoundRowsSymbol) : steinerUnaryThinRoundedRowsMachine.Cfg :=
  roundRowsCfg (some (.field .record)) {pending := pending,shared := shared.reverse,output := output.reverse}

private def roundRowsFeed (key pending shared output : List RoundRowsSymbol) :
    RoundRowsRun (roundRowsCfg (some (.move .copyShared))
        {pending := pending,shared := shared.reverse,output := output.reverse,current := key.reverse})
      (roundRowsCfg (some roundRowsChildStart)
        {live := key++shared,pending := pending,shared := shared.reverse,output := output.reverse})
      (2*shared.length+key.length+3) := by
  let held : RoundRowsWords := {pending := pending,output := output.reverse}
  have copy := roundRowsMove .copyShared shared.reverse {held with current := key.reverse}
  have restore := roundRowsMove .restoreShared shared {held with live := shared,current := key.reverse}
  have feed := roundRowsMove .feedCurrent key.reverse {held with live := shared,shared := shared.reverse}
  simp only [roundRowsSource,roundRowsDestination,roundRowsAfter,roundRowsPut,roundRowsGet,roundRowsPrepend,
    List.foldl_cons,List.foldl_nil,held,List.append_nil,List.reverse_reverse,List.length_reverse] at copy restore feed
  apply roundRowsWithin (roundRowsThen (roundRowsThen copy restore) feed)
  omega

private def roundRowsSave (row pending shared output : List RoundRowsSymbol) :
    RoundRowsRun (roundRowsCfg (some (.move .saveRow))
        {live := row,pending := pending,shared := shared.reverse,output := output.reverse})
      (roundRowsReady pending shared (output++row)) (row.length+1) := by
  have save := roundRowsMove .saveRow row {pending := pending,shared := shared.reverse,output := output.reverse}
  simpa only [roundRowsSource,roundRowsDestination,roundRowsAfter,roundRowsPut,roundRowsGet,roundRowsPrepend,
    roundRowsReady,List.foldl_cons,List.foldl_nil,List.reverse_append] using save

private def roundRowsFinish (shared output : List RoundRowsSymbol) :
    RoundRowsRun (roundRowsReady [] shared output) (haltList steinerUnaryThinRoundedRowsMachine output)
      (shared.length+output.length+3) := by
  let held : RoundRowsWords := {shared := shared.reverse,output := output.reverse}
  have empty : RoundRowsRun (roundRowsReady [] shared output) (roundRowsCfg (some (.move .dropShared)) held) 1 := by
    apply roundRowsOne
    change some (⟨some (.move .dropShared),roundRowsInitial,Function.update
      (roundRowsTapes held) (roundRowsSlot .pending) []⟩ : steinerUnaryThinRoundedRowsMachine.Cfg) = _
    rw [roundRowsTapeWrite]
    rfl
  have drop := roundRowsMove .dropShared shared.reverse {output := output.reverse}
  have finish := roundRowsMove .finish output.reverse {}
  simp only [roundRowsSource,roundRowsDestination,roundRowsAfter,roundRowsPut,roundRowsGet,roundRowsPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at drop finish
  rw [roundRowsHalt]
  apply roundRowsWithin (roundRowsThen (roundRowsThen empty drop) finish)
  omega

private def roundRowsHeld (pending shared output : List RoundRowsSymbol) : RoundRowsWords :=
  {pending := pending,shared := shared.reverse,output := output.reverse}

private noncomputable def roundRowsMounted (held : RoundRowsWords) (c : RoundRowsChild.Cfg) :
    steinerUnaryThinRoundedRowsMachine.Cfg :=
  StackIndexEmbedding.configuration roundRowsChildSlots (roundRowsTapes held)
    (roundRowsChildTag.returningConfiguration (.move .saveRow) c)

private theorem roundRowsHeldBelow (pending shared output : List RoundRowsSymbol) (i : Fin 25) (below : i.val < 19) :
    roundRowsTapes (roundRowsHeld pending shared output) i = [] := by
  have apart (j : Fin 25) (above : 19 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [roundRowsHeld,roundRowsTapes,apart 19 (by decide),apart 20 (by decide),apart 21 (by decide),
    apart 22 (by decide),apart 23 (by decide),apart 24 (by decide)]

private theorem roundRowsBoundary (pending shared output : List RoundRowsSymbol) (port : Fin 19)
    (hostPort : RoundRowsPort) (portEq : roundRowsChildSlots port = roundRowsSlot hostPort)
    (word : List RoundRowsSymbol) (label : RoundRowsLabel) (c : RoundRowsChild.Cfg)
    (atLabel : (roundRowsChildTag.returningConfiguration (.move .saveRow) c).l = some label)
    (atRegister : c.var = RoundRowsChild.initialState) (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    roundRowsMounted (roundRowsHeld pending shared output) c =
      roundRowsCfg (some label) (roundRowsPut (roundRowsHeld pending shared output) hostPort word) := by
  let held := roundRowsHeld pending shared output
  have tapes : StackIndexEmbedding.tapesAt roundRowsChildSlots c.stk (roundRowsTapes held) =
      Function.update (roundRowsTapes held) (roundRowsChildSlots port) word := by
    funext i
    by_cases used : ∃ j, roundRowsChildSlots j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · have below : (roundRowsChildSlots j).val < 19 := j.isLt
        rw [ite_eq_right same,Function.update_of_ne (roundRowsChildSlots.injective.ne same),
          roundRowsHeldBelow pending shared output _ below]
    · have outside : ∀ j, roundRowsChildSlots j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(roundRowsChildTag.returningConfiguration (.move .saveRow) c).l,(none,c.var),
    StackIndexEmbedding.tapesAt roundRowsChildSlots (fun i => (c.stk i).map id) (roundRowsTapes held)⟩ :
    steinerUnaryThinRoundedRowsMachine.Cfg) = _
  simp only [List.map_id]
  rw [atLabel,atRegister,tapes,portEq,roundRowsTapeWrite]
  rfl

private noncomputable def roundRowsRunChild (pending shared saved : List RoundRowsSymbol)
    {input output : List RoundRowsSymbol} {time : ℕ}
    (run : TM2OutputsInTime RoundRowsChild input (some output) time) :
    RoundRowsRun (roundRowsCfg (some roundRowsChildStart)
        {live := input,pending := pending,shared := shared.reverse,output := saved.reverse})
      (roundRowsCfg (some (.move .saveRow))
        {live := output,pending := pending,shared := shared.reverse,output := saved.reverse}) time := by
  let held := roundRowsHeld pending shared saved
  have move {a b : RoundRowsChild.Cfg} (step : RoundRowsChild.step a = some b) :
      steinerUnaryThinRoundedRowsMachine.step (roundRowsMounted held a) = some (roundRowsMounted held b) := by
    have returned := roundRowsChildTag.step_embedded_return (.move .saveRow) (host := roundRowsChildCode) (fun _ => rfl) step
    have lifted := StackIndexEmbedding.step_on roundRowsChildSlots (base := roundRowsChildCode) (roundRowsTapes held)
      (roundRowsChildTag.returningConfiguration (.move .saveRow) a)
    rw [returned] at lifted
    rcases a with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some label => exact lifted
  have first := roundRowsBoundary pending shared saved 0 .live rfl input roundRowsChildStart
    (initList RoundRowsChild input) rfl rfl (fun _ => rfl)
  have last := roundRowsBoundary pending shared saved 0 .live rfl output (.move .saveRow)
    (haltList RoundRowsChild output) rfl rfl (fun _ => rfl)
  have trace := iterate_map_some (roundRowsMounted held) move run.steps run.evals_in_steps
  rw [first,last] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem roundRowsEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private def roundRowsPrepare (samples shared : List RoundRowsSymbol)
    (noDivider : ∀ s ∈ samples, s ≠ roundRowsDivider) :
    let input := samples++roundRowsDivider::shared
    RoundRowsRun (initList steinerUnaryThinRoundedRowsMachine input) (roundRowsReady samples shared [])
      (2*input.length+2) := by
  intro input
  have scan := roundRowsScan .samples samples shared {} noDivider
  have park := roundRowsMove .parkShared shared {current := samples.reverse}
  have feed := roundRowsMove .feedKeys samples.reverse {shared := shared.reverse}
  simp only [roundRowsFieldSource,roundRowsFieldToken,roundRowsFieldEnd,roundRowsFieldMore,roundRowsFieldAfter,
    roundRowsPut,roundRowsGet,roundRowsPrepend,List.foldl_cons,List.foldl_nil,List.append_nil] at scan
  simp only [roundRowsSource,roundRowsDestination,roundRowsAfter,roundRowsPut,roundRowsGet,roundRowsPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park feed
  rw [roundRowsInit]
  apply roundRowsWithin (roundRowsThen (roundRowsThen scan park) feed)
  simp only [input,List.length_append,List.length_cons]
  omega

private def roundRowsLoadRecord (data pending shared output : List RoundRowsSymbol)
    (safe : ∀ s ∈ data, s ≠ roundRowsMark) :
    let key := data++[roundRowsMark]
    RoundRowsRun (roundRowsReady (key++pending) shared output)
      (roundRowsCfg (some (.move .copyShared))
        {pending := pending,shared := shared.reverse,output := output.reverse,current := key.reverse}) key.length := by
  intro key
  have read := roundRowsScan .record data pending {shared := shared.reverse,output := output.reverse} safe
  simpa only [roundRowsFieldSource,roundRowsFieldToken,roundRowsFieldEnd,roundRowsFieldMore,roundRowsFieldAfter,
    roundRowsPut,roundRowsGet,roundRowsPrepend,roundRowsReady,key,List.foldl_cons,List.foldl_nil,List.append_nil,
    List.append_assoc,List.singleton_append,List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,
    List.nil_append,List.length_append,List.length_cons,List.length_nil] using read

/-- The selected keys fit in the original ordered sample stream. -/
theorem steinerUnaryThinRoundedRowsAnswer_length_le {n : ℕ} (rows : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (cells : List (List Bool)) :
    (steinerUnaryThinRoundedRowsAnswer rows factor cells).length ≤ (encodeSteinerUnaryThinRoundingSampleStream rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rows ih =>
    simp only [steinerUnaryThinRoundedRowsAnswer,encodeSteinerUnaryThinRoundingSampleStream,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (steinerUnaryThinRoundingPacketAnswer_length_le row.arc row.sample factor cells) ih

private noncomputable def roundRowsStepTime (size : ℕ) : ℕ :=
  steinerUnaryThinRoundingPacketMachine_polytime.time.eval size+3*size+4

private noncomputable def roundRowsStep {n : ℕ} (row : BinaryThinThresholdRow n) (factor : List Bool)
    (cells : List (List Bool)) (pending output : List RoundRowsSymbol) (size : ℕ)
    (fits : (encodeSteinerUnaryThinRoundingPacket row.arc row.sample factor cells).length ≤ size) :
    let shared := encodeSteinerUnaryThinRoundingShared n factor cells
    let key := encodeSteinerUnaryThinRoundingSample row.arc row.sample
    let response := steinerUnaryThinRoundingPacketAnswer row.arc row.sample factor cells
    RoundRowsRun (roundRowsReady (key++pending) shared output) (roundRowsReady pending shared (output++response))
      (roundRowsStepTime size) := by
  intro shared key response
  let input := encodeSteinerUnaryThinRoundingPacket row.arc row.sample factor cells
  let p := steinerUnaryThinRoundingPacketMachine_polytime.time
  let args : Σ n : ℕ, (Fin n × Fin n) × List Bool × List Bool × List (List Bool) :=
    ⟨n,row.arc,row.sample,factor,cells⟩
  have cell : TM2OutputsInTime RoundRowsChild input (some response) (p.eval input.length) := by
    simpa only [steinerUnaryThinRoundingPacketMachine_polytime,Equiv.refl,List.map_id_fun,id_eq,args,p,input,response]
      using steinerUnaryThinRoundingPacketMachine_polytime.outputsFun args
  have keyShape : key = roundRowsData row++[roundRowsMark] := roundRowsRecord row
  have inputShape : input = key++shared := rfl
  have take := roundRowsLoadRecord (roundRowsData row) pending shared output (roundRowsRecordSafe row)
  dsimp only at take
  rw [← keyShape] at take
  have feed := roundRowsFeed key pending shared output
  rw [← inputShape] at feed
  have run := roundRowsRunChild pending shared output cell
  have save := roundRowsSave response pending shared output
  apply roundRowsWithin (roundRowsThen (roundRowsThen (roundRowsThen take feed) run) save)
  have responseFits : response.length ≤ key.length := steinerUnaryThinRoundingPacketAnswer_length_le row.arc row.sample factor cells
  have inputLen : input.length = key.length+shared.length := by rw [inputShape,List.length_append]
  have callTime := roundRowsEvalMono p fits
  change p.eval input.length ≤ p.eval size at callTime
  change input.length ≤ size at fits
  change key.length+(2*shared.length+key.length+3)+p.eval input.length+(response.length+1) ≤ p.eval size+3*size+4
  omega

private noncomputable def roundRowsLoop {n : ℕ} (rows : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (cells : List (List Bool)) (output : List RoundRowsSymbol) (size maximum : ℕ)
    (frameFits : (encodeSteinerUnaryThinRoundingSampleStream rows).length+
      (encodeSteinerUnaryThinRoundingShared n factor cells).length ≤ size)
    (outputFits : output.length+(encodeSteinerUnaryThinRoundingSampleStream rows).length ≤ maximum) :
    let shared := encodeSteinerUnaryThinRoundingShared n factor cells
    RoundRowsRun (roundRowsReady (encodeSteinerUnaryThinRoundingSampleStream rows) shared output)
      (haltList steinerUnaryThinRoundedRowsMachine (output++steinerUnaryThinRoundedRowsAnswer rows factor cells))
      (rows.length*roundRowsStepTime size+shared.length+maximum+3) := by
  intro shared
  induction rows generalizing output with
  | nil =>
    simp only [encodeSteinerUnaryThinRoundingSampleStream,steinerUnaryThinRoundedRowsAnswer,List.flatMap_nil,List.append_nil,
      List.length_nil,Nat.zero_mul,Nat.zero_add] at outputFits ⊢
    apply roundRowsWithin (roundRowsFinish shared output)
    omega
  | cons row rows ih =>
    let key := encodeSteinerUnaryThinRoundingSample row.arc row.sample
    let pending := encodeSteinerUnaryThinRoundingSampleStream rows
    let word := steinerUnaryThinRoundingPacketAnswer row.arc row.sample factor cells
    have split : encodeSteinerUnaryThinRoundingSampleStream (row::rows) = key++pending := rfl
    have firstLen : (encodeSteinerUnaryThinRoundingPacket row.arc row.sample factor cells).length = key.length+shared.length :=
      List.length_append
    have restLen : (encodeSteinerUnaryThinRoundingSampleStream (row::rows)).length = key.length+pending.length := by
      rw [split,List.length_append]
    have firstFits : (encodeSteinerUnaryThinRoundingPacket row.arc row.sample factor cells).length ≤ size := by
      change _+shared.length ≤ size at frameFits
      omega
    have tailFits : pending.length+shared.length ≤ size := by
      change _+shared.length ≤ size at frameFits
      omega
    have wordFits : word.length ≤ key.length := steinerUnaryThinRoundingPacketAnswer_length_le row.arc row.sample factor cells
    have nextBudget : (output++word).length+pending.length ≤ maximum := by
      rw [List.length_append]
      omega
    have first := roundRowsStep row factor cells pending output size firstFits
    have tail := ih (output++word) tailFits nextBudget
    rw [split]
    change RoundRowsRun _ (haltList steinerUnaryThinRoundedRowsMachine (output++(word++steinerUnaryThinRoundedRowsAnswer rows factor cells))) _
    rw [← List.append_assoc]
    apply roundRowsWithin (roundRowsThen first tail)
    simp only [List.length_cons,Nat.succ_mul]
    omega

/-- Charge one row query per supplied record and the original shared scans. -/
noncomputable def steinerUnaryThinRoundedRowsTime (size : ℕ) : ℕ :=
  size*roundRowsStepTime size+4*size+5

/-- The ordered native scan returns the preserved qualifying keys with all work tapes clear. -/
noncomputable def steinerUnaryThinRoundedRowsMachine_run {n : ℕ} (rows : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (cells : List (List Bool)) :
    let input := encodeSteinerUnaryThinRoundedRows rows factor cells
    TM2OutputsInTime steinerUnaryThinRoundedRowsMachine input (some (steinerUnaryThinRoundedRowsAnswer rows factor cells))
      (steinerUnaryThinRoundedRowsTime input.length) := by
  let I := encodeSteinerUnaryThinRoundedRows rows factor cells
  let X := I.length
  let K := encodeSteinerUnaryThinRoundingSampleStream rows
  let S := encodeSteinerUnaryThinRoundingShared n factor cells
  have size : X = K.length+1+S.length := by
    change (K++roundRowsDivider::S).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have count : rows.length ≤ K.length := roundRowsStreamCount rows
  have rowsFit : rows.length ≤ X := by omega
  have frameFits : K.length+S.length ≤ X := by omega
  have outputFits : ([] : List RoundRowsSymbol).length+K.length ≤ X := by simp only [List.length_nil,Nat.zero_add]; omega
  have prepare := roundRowsPrepare K S (roundRowsStreamSafe rows)
  have loop := roundRowsLoop rows factor cells [] X X frameFits outputFits
  simp only [List.nil_append] at loop
  change TM2OutputsInTime steinerUnaryThinRoundedRowsMachine I (some (steinerUnaryThinRoundedRowsAnswer rows factor cells))
    (steinerUnaryThinRoundedRowsTime X)
  apply roundRowsWithin (roundRowsThen prepare loop)
  have calls := Nat.mul_le_mul_right (roundRowsStepTime X) rowsFit
  change 2*X+2+(rows.length*roundRowsStepTime X+S.length+X+3) ≤ X*roundRowsStepTime X+4*X+5
  omega

/-- A uniform polynomial measures the supplied samples and shared rounding state. -/
noncomputable def steinerUnaryThinRoundedRowsMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (BinaryThinThresholdRow n) × List Bool × List (List Bool) =>
        encodeSteinerUnaryThinRoundedRows input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryThinRoundedRowsAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryThinRoundedRowsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*(steinerUnaryThinRoundingPacketMachine_polytime.time+Polynomial.C 3*Polynomial.X+Polynomial.C 4)+
    Polynomial.C 4*Polynomial.X+Polynomial.C 5
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryThinRoundedRowsTime,roundRowsStepTime] using
      steinerUnaryThinRoundedRowsMachine_run input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
