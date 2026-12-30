import OnlineReachabilityPreservers.SteinerUnaryThinCapacityRowMachine

/-! Build the complete ordered signed capacity table from one copy of the thin state. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinTableSymbol := SteinerGraphSeedStartSymbol
private def thinTableTally : ThinTableSymbol := steinerGraphSeedWordSymbol (some true)
private def thinTableEnd : ThinTableSymbol := steinerGraphSeedWordSymbol none
private def thinTableMark : ThinTableSymbol := Sum.inl ()
private abbrev thinTableTallies (n : ℕ) : List ThinTableSymbol := List.replicate n thinTableTally
private def thinTableKey (n : ℕ) : List ThinTableSymbol := thinTableTallies n++[thinTableEnd]

private theorem thinTableHeader (n : ℕ) : encodeSteinerUnaryResidualGraph (n := n) [] = thinTableKey n := by
  change thinTableKey n++[] = thinTableKey n
  exact List.append_nil _

/-- The header and ordered keys precede a single copy of the active arcs, loads and ceiling. -/
def encodeSteinerUnaryThinCapacityTable {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) : List ThinTableSymbol :=
  encodeSteinerUnaryResidualGraph (n := n) []++(encodeSteinerUnaryCutRowStream keys++
    thinTableMark::encodeSteinerUnaryThinCapacityShared active cells ceiling)

/-- Return the signed separator frame for the exact capacities and zero initial flow. -/
def steinerUnaryThinCapacityTableAnswer {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) : List ThinTableSymbol :=
  encodeSteinerUnaryResidualGraph (steinerThinCapacitySignedRows active keys cells ceiling)

private theorem thinTableArcStreamCons {n : ℕ} (arc : Fin n × Fin n) (keys : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (arc::keys) = encodeSteinerUnaryCutRowStream [arc]++encodeSteinerUnaryCutRowStream keys := by
  unfold encodeSteinerUnaryCutRowStream
  change (encodeSteinerUnaryArcRows ([steinerUnaryArcValues arc]++keys.map steinerUnaryArcValues)).map
    steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_append,List.map_append]
  rfl

private theorem thinTableArcStreamOne {n : ℕ} (arc : Fin n × Fin n) : encodeSteinerUnaryCutRowStream [arc] =
    thinTableKey arc.1.val++thinTableKey arc.2.val := by
  change (encodeSteinerUnaryArcRows [(arc.1.val,arc.2.val)]).map steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_cons]
  simp only [encodeSteinerUnaryArcRows,List.flatMap_nil,List.map_append,List.map_cons,List.map_replicate,
    thinTableTally,thinTableTallies,thinTableEnd,thinTableKey,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private theorem thinTableStreamNoMark {n : ℕ} (keys : List (Fin n × Fin n)) :
    ∀ s ∈ encodeSteinerUnaryCutRowStream keys, s ≠ thinTableMark := by
  intro s member
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp member
  intro same
  cases same

private theorem thinTableStreamCount {n : ℕ} (keys : List (Fin n × Fin n)) :
    keys.length ≤ (encodeSteinerUnaryCutRowStream keys).length := by
  induction keys with
  | nil => simp
  | cons arc keys ih =>
    rw [thinTableArcStreamCons,thinTableArcStreamOne]
    simp only [thinTableKey,List.length_cons,List.length_append]
    omega

private theorem thinTableStreamMemberLength {n : ℕ} (keys : List (Fin n × Fin n)) (arc : Fin n × Fin n)
    (present : arc ∈ keys) : (encodeSteinerUnaryCutRowStream [arc]).length ≤ (encodeSteinerUnaryCutRowStream keys).length := by
  induction keys with
  | nil => contradiction
  | cons key keys ih =>
    rw [thinTableArcStreamCons key keys,List.length_append]
    rcases List.mem_cons.mp present with same | tail
    · subst key
      omega
    · have bound := ih tail
      omega

private theorem thinTableFlatMapLength {α β : Type} (keys : List α) (encode : α → List β) (size : ℕ)
    (bound : ∀ key ∈ keys, (encode key).length ≤ size) : (keys.flatMap encode).length ≤ keys.length*size := by
  induction keys with
  | nil => simp
  | cons key keys ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have first := bound key List.mem_cons_self
    have rest := ih fun other here => bound other (List.mem_cons_of_mem _ here)
    omega

/-- The complete table uses at most a quadratic number of symbols in its original input. -/
theorem steinerUnaryThinCapacityTableAnswer_length_le {n : ℕ} (active keys : List (Fin n × Fin n))
    (cells : List (List Bool)) (ceiling : List Bool) :
    let size := (encodeSteinerUnaryThinCapacityTable active keys cells ceiling).length
    (steinerUnaryThinCapacityTableAnswer active keys cells ceiling).length ≤ size+size*size := by
  intro size
  let H := encodeSteinerUnaryResidualGraph (n := n) []
  let K := encodeSteinerUnaryCutRowStream keys
  let S := encodeSteinerUnaryThinCapacityShared active cells ceiling
  have frameSize : size = H.length+K.length+1+S.length := by
    change (H++(K++thinTableMark::S)).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have each (arc : Fin n × Fin n) (present : arc ∈ keys) :
      (steinerUnaryThinCapacityRowAnswer active cells ceiling arc).length ≤ size := by
    apply (steinerUnaryThinCapacityRowAnswer_length_le active cells ceiling arc).trans
    rw [encodeSteinerUnaryThinCapacityRow_append,List.length_append]
    have keyFits := thinTableStreamMemberLength keys arc present
    change _ ≤ K.length at keyFits
    change _+S.length ≤ size
    omega
  have rows := thinTableFlatMapLength keys (steinerUnaryThinCapacityRowAnswer active cells ceiling) size each
  have count : keys.length ≤ K.length := thinTableStreamCount keys
  have times : keys.length*size ≤ size*size := Nat.mul_le_mul_right _ (by omega)
  rw [steinerUnaryThinCapacityTableAnswer,steinerUnaryThinCapacityRowAnswer_signed,List.length_append]
  change H.length+_ ≤ _
  omega

private abbrev ThinTableChild := steinerUnaryThinCapacityRowMachine
private instance : Fintype ThinTableChild.Λ := ThinTableChild.ΛFin
private instance : Fintype ThinTableChild.σ := ThinTableChild.σFin

private inductive ThinTableMove where
  | parkShared | feedKeys | copyShared | restoreShared | feedCurrent
  | saveRow | dropShared | finish
  deriving DecidableEq

private instance : Fintype ThinTableMove where
  elems := {.parkShared,.feedKeys,.copyShared,.restoreShared,.feedCurrent,.saveRow,.dropShared,.finish}
  complete := by intro part; cases part <;> simp

private inductive ThinTableField where
  | header | allKeys | first | second
  deriving DecidableEq

private instance : Fintype ThinTableField where
  elems := {.header,.allKeys,.first,.second}
  complete := by intro field; cases field <;> simp

private inductive ThinTableLabel where
  | field (field : ThinTableField) | move (part : ThinTableMove) | child (label : ThinTableChild.Λ)
  deriving Fintype

private inductive ThinTablePort where
  | live | row | pending | shared | copy | current | output | answer
  deriving DecidableEq

private def thinTableSlot : ThinTablePort → Fin 23
  | .live => 0
  | .row => 16
  | .pending => 17
  | .shared => 18
  | .copy => 19
  | .current => 20
  | .output => 21
  | .answer => 22

private abbrev ThinTableRegister := Option ThinTableSymbol × ThinTableChild.σ
private abbrev ThinTableCode := StackMachineTag.Program (Fin 23) ThinTableSymbol ThinTableLabel ThinTableRegister

private def thinTableInitial : ThinTableRegister := (none,ThinTableChild.initialState)
private def thinTableNext (label : ThinTableLabel) : ThinTableCode := load (fun _ => thinTableInitial) (goto fun _ => label)
private def thinTableStop : ThinTableCode := load (fun _ => thinTableInitial) halt
private def thinTablePop (port : ThinTablePort) (rest : ThinTableCode) : ThinTableCode :=
  pop (thinTableSlot port) (fun _ word => (word,ThinTableChild.initialState)) rest
private def thinTableKeep (ports : List ThinTablePort) (rest : ThinTableCode) : ThinTableCode :=
  ports.foldr (fun port code => push (thinTableSlot port) (fun r => r.1.getD thinTableMark) code) rest

private def thinTableFieldSource : ThinTableField → ThinTablePort
  | .header | .allKeys => .live
  | .first | .second => .pending

private def thinTableFieldMore : ThinTableField → List ThinTablePort
  | .header => [.output]
  | .allKeys | .first | .second => [.current]

private def thinTableFieldEnd : ThinTableField → List ThinTablePort
  | .allKeys => []
  | field => thinTableFieldMore field

private def thinTableFieldToken : ThinTableField → ThinTableSymbol
  | .allKeys => thinTableMark
  | _ => thinTableEnd

private def thinTableFieldAfter : ThinTableField → ThinTableLabel
  | .header => .field .allKeys
  | .allKeys => .move .parkShared
  | .first => .field .second
  | .second => .move .copyShared

private def thinTableSource : ThinTableMove → ThinTablePort
  | .parkShared => .live
  | .feedKeys | .feedCurrent => .current
  | .copyShared | .dropShared => .shared
  | .restoreShared => .copy
  | .saveRow => .row
  | .finish => .output

private def thinTableDestination : ThinTableMove → List ThinTablePort
  | .parkShared | .restoreShared => [.shared]
  | .feedKeys => [.pending]
  | .copyShared => [.live,.copy]
  | .feedCurrent => [.live]
  | .saveRow => [.output]
  | .dropShared => []
  | .finish => [.answer]

private def thinTableChildStart : ThinTableLabel := .child ThinTableChild.main

private def thinTableAfter : ThinTableMove → Option ThinTableLabel
  | .parkShared => some (.move .feedKeys)
  | .feedKeys | .saveRow => some (.field .first)
  | .copyShared => some (.move .restoreShared)
  | .restoreShared => some (.move .feedCurrent)
  | .feedCurrent => some thinTableChildStart
  | .dropShared => some (.move .finish)
  | .finish => none

private def thinTableChildTag :
    StackMachineTag ThinTableSymbol ThinTableSymbol ThinTableChild.Λ ThinTableLabel ThinTableChild.σ ThinTableRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinTableChildSlots : Fin 17 ↪ Fin 23 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 23 → ℕ) same)

private def thinTableChildCode : ThinTableLabel →
    StackMachineTag.Program (Fin 17) ThinTableSymbol ThinTableLabel ThinTableRegister
  | .child label => thinTableChildTag.returningStatement (.move .saveRow) (ThinTableChild.m label)
  | _ => halt

private def thinTableProgram : ThinTableLabel → ThinTableCode
  | .field field => thinTablePop (thinTableFieldSource field) <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some (thinTableFieldToken field)))
          (thinTableKeep (thinTableFieldEnd field) (thinTableNext (thinTableFieldAfter field)))
          (thinTableKeep (thinTableFieldMore field) (thinTableNext (.field field))))
        (thinTableNext (.move .dropShared))
  | .move part => thinTablePop (thinTableSource part) <|
      branch (fun r => r.1.isSome)
        (thinTableKeep (thinTableDestination part) (thinTableNext (.move part)))
        ((thinTableAfter part).elim thinTableStop thinTableNext)
  | .child label => StackIndexEmbedding.statement thinTableChildSlots (thinTableChildCode (.child label))

/-- Reuse the shared thin state for every key and return the original ordered signed table. -/
abbrev steinerUnaryThinCapacityTableMachine : FinTM2 where
  K := Fin 23
  k₀ := 0
  k₁ := 22
  Γ _ := ThinTableSymbol
  Λ := ThinTableLabel
  main := .field .header
  σ := ThinTableRegister
  initialState := thinTableInitial
  m := thinTableProgram

@[ext]
private structure ThinTableWords where
  live : List ThinTableSymbol := []
  row : List ThinTableSymbol := []
  pending : List ThinTableSymbol := []
  shared : List ThinTableSymbol := []
  copy : List ThinTableSymbol := []
  current : List ThinTableSymbol := []
  output : List ThinTableSymbol := []
  answer : List ThinTableSymbol := []

private def thinTableGet (words : ThinTableWords) : ThinTablePort → List ThinTableSymbol
  | .live => words.live
  | .row => words.row
  | .pending => words.pending
  | .shared => words.shared
  | .copy => words.copy
  | .current => words.current
  | .output => words.output
  | .answer => words.answer

private def thinTablePut (words : ThinTableWords) (port : ThinTablePort) (word : List ThinTableSymbol) : ThinTableWords :=
  match port with
  | .live => {words with live := word}
  | .row => {words with row := word}
  | .pending => {words with pending := word}
  | .shared => {words with shared := word}
  | .copy => {words with copy := word}
  | .current => {words with current := word}
  | .output => {words with output := word}
  | .answer => {words with answer := word}

private def thinTableTapes (words : ThinTableWords) (i : Fin 23) : List ThinTableSymbol :=
  if i = 0 then words.live else if i = 16 then words.row else if i = 17 then words.pending
  else if i = 18 then words.shared else if i = 19 then words.copy else if i = 20 then words.current
  else if i = 21 then words.output else if i = 22 then words.answer else []

private def thinTableCfg (label : Option ThinTableLabel) (words : ThinTableWords) : steinerUnaryThinCapacityTableMachine.Cfg :=
  ⟨label,thinTableInitial,thinTableTapes words⟩

private abbrev ThinTableRun (a b : steinerUnaryThinCapacityTableMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinCapacityTableMachine.step a (some b) time

private def thinTableOne {a b : steinerUnaryThinCapacityTableMachine.Cfg}
    (step : steinerUnaryThinCapacityTableMachine.step a = some b) : ThinTableRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def thinTableThen {a b c : steinerUnaryThinCapacityTableMachine.Cfg} {x y : ℕ}
    (first : ThinTableRun a b x) (second : ThinTableRun b c y) : ThinTableRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def thinTableWithin {a b : steinerUnaryThinCapacityTableMachine.Cfg} {x y : ℕ}
    (run : ThinTableRun a b x) (fits : x ≤ y) : ThinTableRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem thinTableTapeRead (words : ThinTableWords) (port : ThinTablePort) :
    thinTableTapes words (thinTableSlot port) = thinTableGet words port := by
  cases port <;> rfl

private theorem thinTableTapeWrite (words : ThinTableWords) (port : ThinTablePort) (data : List ThinTableSymbol) :
    Function.update (thinTableTapes words) (thinTableSlot port) data =
      thinTableTapes (thinTablePut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem thinTableGetPut (words : ThinTableWords) (port read : ThinTablePort) (data : List ThinTableSymbol) :
    thinTableGet (thinTablePut words port data) read = if read = port then data else thinTableGet words read := by
  cases port <;> cases read <;> rfl

private theorem thinTablePutPut (words : ThinTableWords) (port : ThinTablePort)
    (first second : List ThinTableSymbol) :
    thinTablePut (thinTablePut words port first) port second = thinTablePut words port second := by
  cases port <;> rfl

private theorem thinTableWordsEq {a b : ThinTableWords} (equal : ∀ port, thinTableGet a port = thinTableGet b port) :
    a = b :=
  ThinTableWords.ext
    (equal .live) (equal .row) (equal .pending) (equal .shared) (equal .copy) (equal .current) (equal .output) (equal .answer)

private def thinTablePrepend (ports : List ThinTablePort) (data : List ThinTableSymbol)
    (words : ThinTableWords) : ThinTableWords :=
  ports.foldl (fun ws port => thinTablePut ws port (data++thinTableGet ws port)) words

private theorem thinTablePrependRead (ports : List ThinTablePort) (unique : ports.Nodup)
    (data : List ThinTableSymbol) (words : ThinTableWords) (port : ThinTablePort) :
    thinTableGet (thinTablePrepend ports data words) port =
      if port ∈ ports then data++thinTableGet words port else thinTableGet words port := by
  induction ports generalizing words with
  | nil => simp [thinTablePrepend]
  | cons first rest ih =>
    let next := thinTablePut words first (data++thinTableGet words first)
    have separate := List.nodup_cons.mp unique
    change thinTableGet (thinTablePrepend rest data next) port =
      if port ∈ first::rest then data++thinTableGet words port else thinTableGet words port
    rw [ih separate.2,thinTableGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem thinTablePrependEmpty (ports : List ThinTablePort) (unique : ports.Nodup) (words : ThinTableWords) :
    thinTablePrepend ports [] words = words := by
  apply thinTableWordsEq
  intro port
  simp only [thinTablePrependRead ports unique,List.nil_append,ite_self]

private theorem thinTablePrependAppend (ports : List ThinTablePort) (unique : ports.Nodup)
    (first second : List ThinTableSymbol) (words : ThinTableWords) :
    thinTablePrepend ports first (thinTablePrepend ports second words) = thinTablePrepend ports (first++second) words := by
  apply thinTableWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [thinTablePrependRead ports unique,present,List.append_assoc]

private theorem thinTablePrependWrite (ports : List ThinTablePort) (unique : ports.Nodup)
    (part : ThinTablePort) (apart : part ∉ ports) (prefixWord data : List ThinTableSymbol) (words : ThinTableWords) :
    thinTablePrepend ports prefixWord (thinTablePut words part data) =
      thinTablePut (thinTablePrepend ports prefixWord words) part data := by
  apply thinTableWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [thinTablePrependRead ports unique,thinTableGetPut,apart]
  · simp [thinTablePrependRead ports unique,thinTableGetPut,same]

private theorem thinTableKeepStepAux (ports : List ThinTablePort) (symbol : ThinTableSymbol)
    (rest : ThinTableCode) (words : ThinTableWords) :
    TM2.stepAux (thinTableKeep ports rest)
        (some symbol,ThinTableChild.initialState)
        (thinTableTapes words) =
      TM2.stepAux rest
        (some symbol,ThinTableChild.initialState)
        (thinTableTapes (thinTablePrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (thinTableKeep ports rest) _ (Function.update (thinTableTapes words) (thinTableSlot port)
        (symbol::thinTableTapes words (thinTableSlot port))) = _
    rw [thinTableTapeRead,thinTableTapeWrite]
    exact ih _

private theorem thinTableMoveUnique (part : ThinTableMove) : (thinTableDestination part).Nodup := by
  cases part <;> decide +revert

private theorem thinTableMoveApart (part : ThinTableMove) : thinTableSource part ∉ thinTableDestination part := by
  cases part <;> decide +revert

private theorem thinTableMoveOne (part : ThinTableMove) (symbol : ThinTableSymbol) (tail : List ThinTableSymbol)
    (words : ThinTableWords) :
    steinerUnaryThinCapacityTableMachine.step
      (thinTableCfg (some (.move part)) (thinTablePut words (thinTableSource part) (symbol::tail))) =
      some (thinTableCfg (some (.move part))
        (thinTablePut (thinTablePrepend (thinTableDestination part) [symbol] words) (thinTableSource part) tail)) := by
  change some (TM2.stepAux (thinTableProgram (.move part)) thinTableInitial
    (thinTableTapes (thinTablePut words (thinTableSource part) (symbol::tail)))) = _
  simp only [thinTableProgram,thinTablePop,TM2.stepAux,thinTableTapeRead,thinTableGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,thinTableTapeWrite,thinTablePutPut]
  rw [thinTableKeepStepAux,thinTablePrependWrite _ (thinTableMoveUnique part) _ (thinTableMoveApart part)]
  rfl

private theorem thinTableMoveLast (part : ThinTableMove) (words : ThinTableWords) :
    steinerUnaryThinCapacityTableMachine.step
      (thinTableCfg (some (.move part)) (thinTablePut words (thinTableSource part) [])) =
      some (thinTableCfg (thinTableAfter part) (thinTablePut words (thinTableSource part) [])) := by
  change some (TM2.stepAux (thinTableProgram (.move part)) thinTableInitial
    (thinTableTapes (thinTablePut words (thinTableSource part) []))) = _
  simp only [thinTableProgram,thinTablePop,TM2.stepAux,thinTableTapeRead,thinTableGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,thinTableTapeWrite,thinTablePutPut]
  cases thinTableAfter part <;> rfl

private def thinTableMove (part : ThinTableMove) (word : List ThinTableSymbol) (words : ThinTableWords) :
    ThinTableRun (thinTableCfg (some (.move part)) (thinTablePut words (thinTableSource part) word))
      (thinTableCfg (thinTableAfter part) (thinTablePut
        (thinTablePrepend (thinTableDestination part) word.reverse words) (thinTableSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,thinTablePrependEmpty _ (thinTableMoveUnique part)]
    exact thinTableOne (thinTableMoveLast part words)
  | cons symbol word ih =>
    have first := thinTableOne (thinTableMoveOne part symbol word words)
    have all := thinTableThen first (ih (thinTablePrepend (thinTableDestination part) [symbol] words))
    rw [thinTablePrependAppend _ (thinTableMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem thinTableMoreUnique (field : ThinTableField) : (thinTableFieldMore field).Nodup := by
  cases field <;> decide

private theorem thinTableEndUnique (field : ThinTableField) : (thinTableFieldEnd field).Nodup := by
  cases field <;> decide

private theorem thinTableMoreApart (field : ThinTableField) : thinTableFieldSource field ∉ thinTableFieldMore field := by
  cases field <;> decide

private theorem thinTableEndApart (field : ThinTableField) : thinTableFieldSource field ∉ thinTableFieldEnd field := by
  cases field <;> decide

private theorem thinTableReadOne (field : ThinTableField) (symbol : ThinTableSymbol) (remaining : List ThinTableSymbol)
    (words : ThinTableWords) (different : symbol ≠ thinTableFieldToken field) :
    steinerUnaryThinCapacityTableMachine.step
      (thinTableCfg (some (.field field)) (thinTablePut words (thinTableFieldSource field) (symbol::remaining))) =
      some (thinTableCfg (some (.field field))
        (thinTablePut (thinTablePrepend (thinTableFieldMore field) [symbol] words) (thinTableFieldSource field) remaining)) := by
  change some (TM2.stepAux (thinTableProgram (.field field)) thinTableInitial (thinTableTapes
    (thinTablePut words (thinTableFieldSource field) (symbol::remaining)))) = _
  simp only [thinTableProgram,thinTablePop,TM2.stepAux,thinTableTapeRead,thinTableGetPut,ite_true,thinTableTapeWrite,
    thinTablePutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
    Option.some.injEq,different,decide_false,Bool.cond_false]
  rw [thinTableKeepStepAux,thinTablePrependWrite _ (thinTableMoreUnique field) _ (thinTableMoreApart field)]
  rfl

private theorem thinTableReadLast (field : ThinTableField) (remaining : List ThinTableSymbol) (words : ThinTableWords) :
    steinerUnaryThinCapacityTableMachine.step (thinTableCfg (some (.field field))
      (thinTablePut words (thinTableFieldSource field) (thinTableFieldToken field::remaining))) =
      some (thinTableCfg (some (thinTableFieldAfter field))
        (thinTablePut (thinTablePrepend (thinTableFieldEnd field) [thinTableFieldToken field] words)
          (thinTableFieldSource field) remaining)) := by
  change some (TM2.stepAux (thinTableProgram (.field field)) thinTableInitial (thinTableTapes
    (thinTablePut words (thinTableFieldSource field) (thinTableFieldToken field::remaining)))) = _
  simp only [thinTableProgram,thinTablePop,TM2.stepAux,thinTableTapeRead,thinTableGetPut,ite_true,thinTableTapeWrite,
    thinTablePutPut,List.head?_cons,List.tail_cons,Option.isSome_some,decide_true,Bool.cond_true]
  rw [thinTableKeepStepAux,thinTablePrependWrite _ (thinTableEndUnique field) _ (thinTableEndApart field)]
  rfl

private def thinTableScan (field : ThinTableField) (data remaining : List ThinTableSymbol) (words : ThinTableWords)
    (noEnd : ∀ s ∈ data, s ≠ thinTableFieldToken field) :
    ThinTableRun (thinTableCfg (some (.field field))
        (thinTablePut words (thinTableFieldSource field) (data++thinTableFieldToken field::remaining)))
      (thinTableCfg (some (thinTableFieldAfter field)) (thinTablePut
        (thinTablePrepend (thinTableFieldEnd field) [thinTableFieldToken field]
          (thinTablePrepend (thinTableFieldMore field) data.reverse words)) (thinTableFieldSource field) remaining))
      (data.length+1) := by
  induction data generalizing words with
  | nil =>
    rw [List.reverse_nil,thinTablePrependEmpty _ (thinTableMoreUnique field)]
    exact thinTableOne (thinTableReadLast field remaining words)
  | cons symbol data ih =>
    have one := thinTableOne (thinTableReadOne field symbol (data++thinTableFieldToken field::remaining) words
      (noEnd symbol List.mem_cons_self))
    have tail := ih (thinTablePrepend (thinTableFieldMore field) [symbol] words)
      (fun other present => noEnd other (List.mem_cons_of_mem _ present))
    have all := thinTableThen one tail
    rw [thinTablePrependAppend _ (thinTableMoreUnique field)] at all
    simpa only [List.reverse_cons,List.length_cons,List.cons_append,Nat.add_comm] using all

private theorem thinTableInit (word : List ThinTableSymbol) :
    initList steinerUnaryThinCapacityTableMachine word = thinTableCfg (some (.field .header)) {live := word} := by
  apply congrArg (fun stk : Fin 23 → List ThinTableSymbol =>
    (⟨some (.field .header),thinTableInitial,stk⟩ : steinerUnaryThinCapacityTableMachine.Cfg))
  funext i
  simp [steinerUnaryThinCapacityTableMachine,thinTableTapes]

private theorem thinTableHalt (word : List ThinTableSymbol) :
    haltList steinerUnaryThinCapacityTableMachine word = thinTableCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 23 → List ThinTableSymbol =>
    (⟨none,thinTableInitial,stk⟩ : steinerUnaryThinCapacityTableMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem thinTableNoDivider (n : ℕ) (symbol : ThinTableSymbol) (member : symbol ∈ thinTableTallies n) :
    symbol ≠ thinTableEnd := by
  have exactSymbol : symbol = thinTableTally := List.eq_of_mem_replicate member
  subst symbol
  decide

private def thinTableReady (pending shared output : List ThinTableSymbol) : steinerUnaryThinCapacityTableMachine.Cfg :=
  thinTableCfg (some (.field .first)) {pending := pending,shared := shared.reverse,output := output.reverse}

private def thinTablePrepare (n : ℕ) (keys shared : List ThinTableSymbol)
    (noMark : ∀ s ∈ keys, s ≠ thinTableMark) :
    let input := thinTableKey n++(keys++thinTableMark::shared)
    ThinTableRun (initList steinerUnaryThinCapacityTableMachine input) (thinTableReady keys shared (thinTableKey n))
      (2*input.length+2) := by
  intro input
  let header := (thinTableKey n).reverse
  have headerShape : header = thinTableEnd::(thinTableTallies n).reverse := by
    simp only [header,thinTableKey,List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append]
  have readHeader := thinTableScan .header (thinTableTallies n) (keys++thinTableMark::shared) {} (thinTableNoDivider n)
  have readKeys := thinTableScan .allKeys keys shared {output := header} noMark
  have park := thinTableMove .parkShared shared {current := keys.reverse,output := header}
  have feed := thinTableMove .feedKeys keys.reverse {shared := shared.reverse,output := header}
  simp only [thinTableFieldSource,thinTableFieldToken,thinTableFieldEnd,thinTableFieldMore,thinTableFieldAfter,
    thinTablePut,thinTableGet,thinTablePrepend,List.foldl_cons,List.foldl_nil,List.append_nil,List.singleton_append]
    at readHeader readKeys
  simp only [thinTableSource,thinTableDestination,thinTableAfter,thinTablePut,thinTableGet,thinTablePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park feed
  rw [← headerShape] at readHeader
  have all := thinTableThen (thinTableThen (thinTableThen readHeader readKeys) park) feed
  have shape : input = thinTableTallies n++thinTableEnd::(keys++thinTableMark::shared) := by
    simp only [input,thinTableKey,List.append_assoc,List.singleton_append]
  rw [thinTableInit,shape]
  apply thinTableWithin all
  simp only [thinTableTallies,List.length_append,List.length_replicate,List.length_cons]
  omega

private def thinTableLoadKey (u v : ℕ) (remaining shared output : List ThinTableSymbol) :
    let key := thinTableKey u++thinTableKey v
    ThinTableRun (thinTableReady (key++remaining) shared output)
      (thinTableCfg (some (.move .copyShared))
        {pending := remaining,shared := shared.reverse,output := output.reverse,current := key.reverse}) key.length := by
  intro key
  let F := thinTableTallies u
  let S := thinTableTallies v
  let firstKey := thinTableEnd::F.reverse
  let held : ThinTableWords := {shared := shared.reverse,output := output.reverse}
  have first := thinTableScan .first F (S++thinTableEnd::remaining) held (thinTableNoDivider u)
  have second := thinTableScan .second S remaining {held with current := firstKey} (thinTableNoDivider v)
  simp only [thinTableFieldSource,thinTableFieldToken,thinTableFieldEnd,thinTableFieldMore,thinTableFieldAfter,
    thinTablePut,thinTableGet,thinTablePrepend,List.foldl_cons,List.foldl_nil,held,List.append_nil,List.singleton_append]
    at first second
  have all := thinTableThen first second
  have keyShape : key++remaining = F++thinTableEnd::(S++thinTableEnd::remaining) := by
    simp only [key,thinTableKey,F,S,List.append_assoc,List.cons_append,List.nil_append]
  have keyReverse : key.reverse = thinTableEnd::(S.reverse++firstKey) := by
    simp only [key,thinTableKey,F,S,firstKey,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append]
  simp only [thinTableReady,keyShape,keyReverse]
  apply thinTableWithin all
  simp only [key,thinTableKey,F,S,List.length_append,List.length_cons,List.length_nil]
  omega

private def thinTableFeed (key pending shared output : List ThinTableSymbol) :
    ThinTableRun (thinTableCfg (some (.move .copyShared))
        {pending := pending,shared := shared.reverse,output := output.reverse,current := key.reverse})
      (thinTableCfg (some thinTableChildStart)
        {live := key++shared,pending := pending,shared := shared.reverse,output := output.reverse})
      (2*shared.length+key.length+3) := by
  let held : ThinTableWords := {pending := pending,output := output.reverse}
  have copy := thinTableMove .copyShared shared.reverse {held with current := key.reverse}
  have restore := thinTableMove .restoreShared shared {held with live := shared,current := key.reverse}
  have feed := thinTableMove .feedCurrent key.reverse {held with live := shared,shared := shared.reverse}
  simp only [thinTableSource,thinTableDestination,thinTableAfter,thinTablePut,thinTableGet,thinTablePrepend,
    List.foldl_cons,List.foldl_nil,held,List.append_nil,List.reverse_reverse,List.length_reverse] at copy restore feed
  apply thinTableWithin (thinTableThen (thinTableThen copy restore) feed)
  omega

private def thinTableSave (row pending shared output : List ThinTableSymbol) :
    ThinTableRun (thinTableCfg (some (.move .saveRow))
        {row := row,pending := pending,shared := shared.reverse,output := output.reverse})
      (thinTableReady pending shared (output++row)) (row.length+1) := by
  have save := thinTableMove .saveRow row {pending := pending,shared := shared.reverse,output := output.reverse}
  simpa only [thinTableSource,thinTableDestination,thinTableAfter,thinTablePut,thinTableGet,thinTablePrepend,
    thinTableReady,List.foldl_cons,List.foldl_nil,List.reverse_append] using save

private def thinTableFinish (shared output : List ThinTableSymbol) :
    ThinTableRun (thinTableReady [] shared output) (haltList steinerUnaryThinCapacityTableMachine output)
      (shared.length+output.length+3) := by
  let held : ThinTableWords := {shared := shared.reverse,output := output.reverse}
  have empty : ThinTableRun (thinTableReady [] shared output) (thinTableCfg (some (.move .dropShared)) held) 1 := by
    apply thinTableOne
    change some (⟨some (.move .dropShared),thinTableInitial,Function.update
      (thinTableTapes held) (thinTableSlot .pending) []⟩ : steinerUnaryThinCapacityTableMachine.Cfg) = _
    rw [thinTableTapeWrite]
    rfl
  have drop := thinTableMove .dropShared shared.reverse {output := output.reverse}
  have finish := thinTableMove .finish output.reverse {}
  simp only [thinTableSource,thinTableDestination,thinTableAfter,thinTablePut,thinTableGet,thinTablePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at drop finish
  rw [thinTableHalt]
  apply thinTableWithin (thinTableThen (thinTableThen empty drop) finish)
  omega

private def thinTableHeld (pending shared output : List ThinTableSymbol) : ThinTableWords :=
  {pending := pending,shared := shared.reverse,output := output.reverse}

private noncomputable def thinTableMounted (held : ThinTableWords) (c : ThinTableChild.Cfg) :
    steinerUnaryThinCapacityTableMachine.Cfg :=
  StackIndexEmbedding.configuration thinTableChildSlots (thinTableTapes held)
    (thinTableChildTag.returningConfiguration (.move .saveRow) c)

private theorem thinTableHeldBelow (pending shared output : List ThinTableSymbol) (i : Fin 23) (below : i.val < 17) :
    thinTableTapes (thinTableHeld pending shared output) i = [] := by
  have apart (j : Fin 23) (above : 17 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [thinTableHeld,thinTableTapes,apart 17 (by decide),apart 18 (by decide),apart 19 (by decide),
    apart 20 (by decide),apart 21 (by decide),apart 22 (by decide)]

private theorem thinTableBoundary (pending shared output : List ThinTableSymbol) (port : Fin 17)
    (hostPort : ThinTablePort) (portEq : thinTableChildSlots port = thinTableSlot hostPort)
    (word : List ThinTableSymbol) (label : ThinTableLabel) (c : ThinTableChild.Cfg)
    (atLabel : (thinTableChildTag.returningConfiguration (.move .saveRow) c).l = some label)
    (atRegister : c.var = ThinTableChild.initialState) (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    thinTableMounted (thinTableHeld pending shared output) c =
      thinTableCfg (some label) (thinTablePut (thinTableHeld pending shared output) hostPort word) := by
  let held := thinTableHeld pending shared output
  have tapes : StackIndexEmbedding.tapesAt thinTableChildSlots c.stk (thinTableTapes held) =
      Function.update (thinTableTapes held) (thinTableChildSlots port) word := by
    funext i
    by_cases used : ∃ j, thinTableChildSlots j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · have below : (thinTableChildSlots j).val < 17 := j.isLt
        rw [ite_eq_right same,Function.update_of_ne (thinTableChildSlots.injective.ne same),
          thinTableHeldBelow pending shared output _ below]
    · have outside : ∀ j, thinTableChildSlots j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(thinTableChildTag.returningConfiguration (.move .saveRow) c).l,(none,c.var),
    StackIndexEmbedding.tapesAt thinTableChildSlots (fun i => (c.stk i).map id) (thinTableTapes held)⟩ :
    steinerUnaryThinCapacityTableMachine.Cfg) = _
  simp only [List.map_id]
  rw [atLabel,atRegister,tapes,portEq,thinTableTapeWrite]
  rfl

private noncomputable def thinTableRunChild (pending shared saved : List ThinTableSymbol)
    {input output : List ThinTableSymbol} {time : ℕ}
    (run : TM2OutputsInTime ThinTableChild input (some output) time) :
    ThinTableRun (thinTableCfg (some thinTableChildStart)
        {live := input,pending := pending,shared := shared.reverse,output := saved.reverse})
      (thinTableCfg (some (.move .saveRow))
        {row := output,pending := pending,shared := shared.reverse,output := saved.reverse}) time := by
  let held := thinTableHeld pending shared saved
  have move {a b : ThinTableChild.Cfg} (step : ThinTableChild.step a = some b) :
      steinerUnaryThinCapacityTableMachine.step (thinTableMounted held a) = some (thinTableMounted held b) := by
    have returned := thinTableChildTag.step_embedded_return (.move .saveRow) (host := thinTableChildCode) (fun _ => rfl) step
    have lifted := StackIndexEmbedding.step_on thinTableChildSlots (base := thinTableChildCode) (thinTableTapes held)
      (thinTableChildTag.returningConfiguration (.move .saveRow) a)
    rw [returned] at lifted
    rcases a with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some label => exact lifted
  have first := thinTableBoundary pending shared saved 0 .live rfl input thinTableChildStart
    (initList ThinTableChild input) rfl rfl (fun _ => rfl)
  have last := thinTableBoundary pending shared saved 16 .row rfl output (.move .saveRow)
    (haltList ThinTableChild output) rfl rfl (fun _ => rfl)
  have trace := iterate_map_some (thinTableMounted held) move run.steps run.evals_in_steps
  rw [first,last] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem thinTableEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private noncomputable def thinTableStepTime (size : ℕ) : ℕ :=
  steinerUnaryThinCapacityRowMachine_polytime.time.eval size+3*size+4

private noncomputable def thinTableStep {n : ℕ} (active : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (arc : Fin n × Fin n) (pending output : List ThinTableSymbol) (size : ℕ)
    (fits : (encodeSteinerUnaryThinCapacityRow active cells ceiling arc).length ≤ size) :
    let shared := encodeSteinerUnaryThinCapacityShared active cells ceiling
    let key := encodeSteinerUnaryCutRowStream [arc]
    let row := steinerUnaryThinCapacityRowAnswer active cells ceiling arc
    ThinTableRun (thinTableReady (key++pending) shared output) (thinTableReady pending shared (output++row))
      (thinTableStepTime size) := by
  intro shared key row
  let input := encodeSteinerUnaryThinCapacityRow active cells ceiling arc
  let p := steinerUnaryThinCapacityRowMachine_polytime.time
  let request : Σ n : ℕ, List (Fin n × Fin n) × List (List Bool) × List Bool × (Fin n × Fin n) :=
    ⟨n,active,cells,ceiling,arc⟩
  have cell : TM2OutputsInTime ThinTableChild input (some row) (p.eval input.length) := by
    simpa only [steinerUnaryThinCapacityRowMachine_polytime,Equiv.refl,List.map_id_fun,id_eq,request,p,input,row] using
      steinerUnaryThinCapacityRowMachine_polytime.outputsFun request
  have keyShape : key = thinTableKey arc.1.val++thinTableKey arc.2.val := thinTableArcStreamOne arc
  have inputShape : input = key++shared := encodeSteinerUnaryThinCapacityRow_append active cells ceiling arc
  have takeKey := thinTableLoadKey arc.1.val arc.2.val pending shared output
  rw [← keyShape] at takeKey
  have feed := thinTableFeed key pending shared output
  rw [← inputShape] at feed
  have run := thinTableRunChild pending shared output cell
  have save := thinTableSave row pending shared output
  apply thinTableWithin (thinTableThen (thinTableThen (thinTableThen takeKey feed) run) save)
  have rowFits : row.length ≤ input.length := steinerUnaryThinCapacityRowAnswer_length_le active cells ceiling arc
  have inputLen : input.length = key.length+shared.length := by rw [inputShape,List.length_append]
  have callTime := thinTableEvalMono p fits
  change p.eval input.length ≤ p.eval size at callTime
  change input.length ≤ size at fits
  change key.length+(2*shared.length+key.length+3)+p.eval input.length+(row.length+1) ≤ p.eval size+3*size+4
  omega

private noncomputable def thinTableLoop {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (output : List ThinTableSymbol) (size maximum : ℕ)
    (frameFits : (encodeSteinerUnaryCutRowStream keys).length+
      (encodeSteinerUnaryThinCapacityShared active cells ceiling).length ≤ size)
    (outputFits : output.length+keys.length*size ≤ maximum) :
    let shared := encodeSteinerUnaryThinCapacityShared active cells ceiling
    ThinTableRun (thinTableReady (encodeSteinerUnaryCutRowStream keys) shared output)
      (haltList steinerUnaryThinCapacityTableMachine
        (output++keys.flatMap (steinerUnaryThinCapacityRowAnswer active cells ceiling)))
      (keys.length*thinTableStepTime size+shared.length+maximum+3) := by
  intro shared
  induction keys generalizing output with
  | nil =>
    simp only [List.flatMap_nil,List.append_nil]
    apply thinTableWithin (thinTableFinish shared output)
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at outputFits ⊢
    omega
  | cons arc keys ih =>
    let key := encodeSteinerUnaryCutRowStream [arc]
    let pending := encodeSteinerUnaryCutRowStream keys
    let word := steinerUnaryThinCapacityRowAnswer active cells ceiling arc
    have split : encodeSteinerUnaryCutRowStream (arc::keys) = key++pending := thinTableArcStreamCons arc keys
    have firstLen : (encodeSteinerUnaryThinCapacityRow active cells ceiling arc).length = key.length+shared.length := by
      rw [encodeSteinerUnaryThinCapacityRow_append,List.length_append]
    have restLen : (encodeSteinerUnaryCutRowStream (arc::keys)).length = key.length+pending.length := by
      rw [split,List.length_append]
    have firstFits : (encodeSteinerUnaryThinCapacityRow active cells ceiling arc).length ≤ size := by
      change _+shared.length ≤ size at frameFits
      omega
    have tailFits : pending.length+shared.length ≤ size := by
      change _+shared.length ≤ size at frameFits
      omega
    have length := (steinerUnaryThinCapacityRowAnswer_length_le active cells ceiling arc).trans firstFits
    have wordFits : word.length ≤ size := length
    have nextBudget : (output++word).length+keys.length*size ≤ maximum := by
      simp only [List.length_cons,Nat.succ_mul] at outputFits
      rw [List.length_append]
      omega
    have first := thinTableStep active cells ceiling arc pending output size firstFits
    have tail := ih (output++word) tailFits nextBudget
    rw [split,List.flatMap_cons,← List.append_assoc]
    apply thinTableWithin (thinTableThen first tail)
    simp only [List.length_cons,Nat.succ_mul]
    omega

/-- The total time includes one call per supplied key and the final table copy. -/
noncomputable def steinerUnaryThinCapacityTableTime (size : ℕ) : ℕ :=
  size*thinTableStepTime size+size*size+4*size+5

/-- Build the complete ordered separator table with all work tapes clear on return. -/
noncomputable def steinerUnaryThinCapacityTableMachine_run {n : ℕ}
    (active keys : List (Fin n × Fin n)) (cells : List (List Bool)) (ceiling : List Bool) :
    let input := encodeSteinerUnaryThinCapacityTable active keys cells ceiling
    TM2OutputsInTime steinerUnaryThinCapacityTableMachine input (some (steinerUnaryThinCapacityTableAnswer active keys cells ceiling))
      (steinerUnaryThinCapacityTableTime input.length) := by
  let I := encodeSteinerUnaryThinCapacityTable active keys cells ceiling
  let X := I.length
  let H := encodeSteinerUnaryResidualGraph (n := n) []
  let K := encodeSteinerUnaryCutRowStream keys
  let S := encodeSteinerUnaryThinCapacityShared active cells ceiling
  have size : X = H.length+K.length+1+S.length := by
    change (H++(K++thinTableMark::S)).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have sharedFits : S.length ≤ X := by omega
  have frameFits : K.length+S.length ≤ X := by omega
  have headerFits : H.length ≤ X := by omega
  have count := thinTableStreamCount keys
  change keys.length ≤ K.length at count
  have keysFit : keys.length ≤ X := by omega
  have outputFits : H.length+keys.length*X ≤ X+X*X :=
    Nat.add_le_add headerFits (Nat.mul_le_mul_right X keysFit)
  have prepare := thinTablePrepare n K S (thinTableStreamNoMark keys)
  rw [← thinTableHeader n] at prepare
  have loop := thinTableLoop active keys cells ceiling H X (X+X*X) frameFits outputFits
  change TM2OutputsInTime steinerUnaryThinCapacityTableMachine I
    (some (steinerUnaryThinCapacityTableAnswer active keys cells ceiling)) (steinerUnaryThinCapacityTableTime X)
  rw [steinerUnaryThinCapacityTableAnswer,steinerUnaryThinCapacityRowAnswer_signed]
  apply thinTableWithin (thinTableThen prepare loop)
  have steps := Nat.mul_le_mul_right (thinTableStepTime X) keysFit
  change 2*X+2+(keys.length*thinTableStepTime X+S.length+(X+X*X)+3) ≤ X*thinTableStepTime X+X*X+4*X+5
  omega

/-- A uniform polynomial bounds table construction in the original frame size. -/
noncomputable def steinerUnaryThinCapacityTableMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List (List Bool) × List Bool =>
        encodeSteinerUnaryThinCapacityTable input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2)
      id (fun input => steinerUnaryThinCapacityTableAnswer input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2) where
  tm := steinerUnaryThinCapacityTableMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*(steinerUnaryThinCapacityRowMachine_polytime.time+Polynomial.C 3*Polynomial.X+Polynomial.C 4)+
    Polynomial.X*Polynomial.X+Polynomial.C 4*Polynomial.X+Polynomial.C 5
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryThinCapacityTableTime,thinTableStepTime] using
      steinerUnaryThinCapacityTableMachine_run input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2

end OnlineReachabilityPreservers
