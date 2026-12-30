import OnlineReachabilityPreservers.SteinerUnaryWeightedCapacityPacketsMachine

/-! Run the weighted separator directly from the current ordered stored table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Separate the fixed separator prefix from the compact request in an outer alphabet. -/
abbrev SteinerWeightedStoredSeparatorSymbol := Unit ⊕ SteinerWeightedCapacityTableSymbol
private abbrev StoredSepSymbol := SteinerWeightedStoredSeparatorSymbol
private def storedSepMark : StoredSepSymbol := Sum.inl ()
private def storedSepWrap (raw : List SteinerWeightedCapacityTableSymbol) : List StoredSepSymbol := raw.map Sum.inr

/-- Supply the fixed separator prefix before the compact weighted table and its query context. -/
def encodeSteinerUnaryWeightedStoredSeparator {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) : List SteinerWeightedStoredSeparatorSymbol :=
  storedSepWrap (encodeSteinerUnaryWeightedSeparator arcs free ceiling [] source target supply)++storedSepMark::
    storedSepWrap (encodeSteinerUnaryWeightedCapacityPackets free ceiling supply rows)

/-- The current stored rows follow the fixed fields without changing those fields. -/
theorem encodeSteinerUnaryWeightedStoredSeparator_append {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling rows source target supply =
      encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling [] source target supply++
        (encodeSteinerUnaryWeightedStateTable rows).map (Sum.inr ∘ Sum.inr ∘ steinerWeightedCapacityFrameSymbol) := by
  let C : List SteinerWeightedCapacityTableSymbol := (encodeSteinerUnaryWeightedCapacityContext free ceiling supply).map Sum.inr
  let R : List SteinerWeightedCapacityTableSymbol :=
    (encodeSteinerUnaryWeightedStateTable rows).map (Sum.inr ∘ steinerWeightedCapacityFrameSymbol)
  have frame : encodeSteinerUnaryWeightedCapacityPackets free ceiling supply rows =
      encodeSteinerUnaryWeightedCapacityPackets free ceiling supply []++R := by
    change C++Sum.inl ()::R = (C++[Sum.inl ()])++R
    simp only [List.append_assoc,List.singleton_append]
  unfold encodeSteinerUnaryWeightedStoredSeparator
  rw [frame]
  simp only [storedSepWrap,R,List.map_append,List.map_map,List.append_assoc,List.cons_append,Function.comp_def]

/-- Return the original separator's marked optional ordered cut with the additional symbol tag. -/
def steinerUnaryWeightedStoredSeparatorAnswer {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) : List SteinerWeightedStoredSeparatorSymbol :=
  storedSepWrap (steinerUnaryWeightedSeparatorAnswer arcs free ceiling rows source target supply)

/-- A present cut has one marker followed by the original ordered arc word. -/
theorem steinerUnaryWeightedStoredSeparatorAnswer_cut {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    steinerUnaryWeightedStoredSeparatorAnswer arcs free ceiling rows source target supply =
      match steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
      | none => []
      | some cut => Sum.inr (Sum.inr (Sum.inl ()))::(encodeSteinerUnaryCutRowStream cut).map (Sum.inr ∘ Sum.inr) := by
  change storedSepWrap ((match steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
    | none => ([] : List SteinerGraphSeedStartSymbol)
    | some cut => Sum.inl ()::encodeSteinerUnaryCutRowStream cut).map Sum.inr) = _
  cases steinerWeightedSeparatorRows arcs free ceiling rows source target supply <;>
    simp only [storedSepWrap,List.map_nil,List.map_cons,List.map_map]

/-- The marked cut fits in the original paid arc stream and one symbol. -/
theorem steinerUnaryWeightedStoredSeparatorAnswer_length_le {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    (steinerUnaryWeightedStoredSeparatorAnswer arcs free ceiling rows source target supply).length ≤
      (encodeSteinerUnaryCutRowStream arcs).length+1 := by
  simpa only [steinerUnaryWeightedStoredSeparatorAnswer,storedSepWrap,List.length_map] using
    steinerUnaryWeightedSeparatorAnswer_length_le arcs free ceiling rows source target supply

/-- The fixed prefix contains the entire original paid arc stream and a separator. -/
theorem steinerUnaryWeightedStoredSeparator_fixed_length {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply : ℕ) :
    (encodeSteinerUnaryCutRowStream arcs).length+1 ≤
      (encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling [] source target supply).length := by
  let key (value : ℕ) : List SteinerGraphSeedStartSymbol :=
    List.replicate value (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none]
  let H := key source.val++(encodeSteinerUnaryCutRowStream arcs++Sum.inl ()::(key supply++key target.val))
  let T := encodeSteinerUnaryWeightedCapacityTable free ceiling supply (n := n) []
  let P := encodeSteinerUnaryWeightedCapacityPackets free ceiling supply (n := n) []
  change _ ≤ (storedSepWrap (H.map Sum.inr++Sum.inl ()::T)++storedSepMark::storedSepWrap P).length
  simp only [storedSepWrap,H,List.length_append,List.length_cons,List.length_map]
  omega

private abbrev StoredSepTable := steinerUnaryWeightedCapacityPacketsMachine
private abbrev StoredSepCut := steinerUnaryWeightedSeparatorMachine
private instance : Fintype StoredSepTable.Λ := StoredSepTable.ΛFin
private instance : Fintype StoredSepTable.σ := StoredSepTable.σFin
private instance : Fintype StoredSepCut.Λ := StoredSepCut.ΛFin
private instance : Fintype StoredSepCut.σ := StoredSepCut.σFin

private inductive StoredSepMove where
  | parkTable | feedTable | feedHeader
  deriving DecidableEq

private instance : Fintype StoredSepMove where
  elems := {.parkTable,.feedTable,.feedHeader}
  complete := by intro part; cases part <;> simp

private inductive StoredSepLabel where
  | header | move (part : StoredSepMove) | done
  | table (label : StoredSepTable.Λ) | cut (label : StoredSepCut.Λ)
  deriving Fintype

private inductive StoredSepPort where
  | input | table | request | answer | header | archive
  deriving DecidableEq

private def storedSepSlot : StoredSepPort → Fin 52
  | .input => 11
  | .table => 12
  | .request => 19
  | .answer => 0
  | .header => 50
  | .archive => 51

private abbrev StoredSepRegister := Option StoredSepSymbol × StoredSepTable.σ × StoredSepCut.σ
private abbrev StoredSepCode := StackMachineTag.Program (Fin 52) StoredSepSymbol StoredSepLabel StoredSepRegister

private def storedSepInitial : StoredSepRegister := (none,StoredSepTable.initialState,StoredSepCut.initialState)
private def storedSepNext (label : StoredSepLabel) : StoredSepCode :=
  load (fun _ => storedSepInitial) (goto fun _ => label)
private def storedSepStop : StoredSepCode := load (fun _ => storedSepInitial) halt
private def storedSepPop (port : StoredSepPort) (rest : StoredSepCode) : StoredSepCode :=
  pop (storedSepSlot port) (fun _ s => (s,StoredSepTable.initialState,StoredSepCut.initialState)) rest
private def storedSepKeep (ports : List StoredSepPort) (rest : StoredSepCode) : StoredSepCode :=
  ports.foldr (fun port code => push (storedSepSlot port) (fun r => r.1.getD storedSepMark) code) rest

private def storedSepTableStart : StoredSepLabel := .table StoredSepTable.main
private def storedSepCutStart : StoredSepLabel := .cut StoredSepCut.main

private def storedSepSource : StoredSepMove → StoredSepPort
  | .parkTable => .table
  | .feedTable => .archive
  | .feedHeader => .header

private def storedSepDestination : StoredSepMove → List StoredSepPort
  | .parkTable => [.archive]
  | .feedTable | .feedHeader => [.request]

private def storedSepAfter : StoredSepMove → Option StoredSepLabel
  | .parkTable => some (.move .feedTable)
  | .feedTable => some (.move .feedHeader)
  | .feedHeader => some storedSepCutStart

private def storedSepTableTag :
    StackMachineTag SteinerWeightedCapacityTableSymbol StoredSepSymbol StoredSepTable.Λ StoredSepLabel StoredSepTable.σ StoredSepRegister where
  writeSymbol := Sum.inr
  readSymbol
    | .inl () => none
    | .inr data => some data
  writeRegister r := (none,r,StoredSepCut.initialState)
  readRegister r := r.2.1
  writeLabel := .table
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def storedSepCutTag :
    StackMachineTag SteinerWeightedCapacityTableSymbol StoredSepSymbol StoredSepCut.Λ StoredSepLabel StoredSepCut.σ StoredSepRegister where
  writeSymbol := Sum.inr
  readSymbol
    | .inl () => none
    | .inr data => some data
  writeRegister r := (none,StoredSepTable.initialState,r)
  readRegister r := r.2.2
  writeLabel := .cut
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def storedSepSlots {k : ℕ} (fits : k ≤ 52) : Fin k ↪ Fin 52 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 52 → ℕ) same)

private def storedSepTableSlots : Fin 17 ↪ Fin 52 := storedSepSlots (by decide)
private def storedSepCutSlots : Fin 50 ↪ Fin 52 := storedSepSlots (by decide)

private def storedSepIsMark : Option StoredSepSymbol → Bool
  | some (.inl ()) => true
  | _ => false

private theorem storedSepIsMark_false {symbol : StoredSepSymbol} (different : symbol ≠ storedSepMark) :
    storedSepIsMark (some symbol) = false := by
  cases symbol with
  | inl marker => cases marker; exact (different rfl).elim
  | inr raw => rfl

private def storedSepProgram : StoredSepLabel → StoredSepCode
  | .header => storedSepPop .input <|
      branch (fun r => r.1.isSome)
        (branch (fun r => storedSepIsMark r.1) (storedSepNext storedSepTableStart)
          (storedSepKeep [.header] (storedSepNext .header)))
        storedSepStop
  | .move part => storedSepPop (storedSepSource part) <|
      branch (fun r => r.1.isSome) (storedSepKeep (storedSepDestination part) (storedSepNext (.move part)))
        ((storedSepAfter part).elim storedSepStop storedSepNext)
  | .done => storedSepStop
  | .table label => StackIndexEmbedding.statement storedSepTableSlots
      (storedSepTableTag.returningStatement (.move .parkTable) (StoredSepTable.m label))
  | .cut label => StackIndexEmbedding.statement storedSepCutSlots
      (storedSepCutTag.returningStatement .done (StoredSepCut.m label))

/-- Restore the exact separator requests from the compact table and run the native search. -/
abbrev steinerUnaryWeightedStoredSeparatorMachine : FinTM2 where
  K := Fin 52
  k₀ := 11
  k₁ := 0
  Γ _ := StoredSepSymbol
  Λ := StoredSepLabel
  main := .header
  σ := StoredSepRegister
  initialState := storedSepInitial
  m := storedSepProgram

@[ext]
private structure StoredSepWords where
  input : List StoredSepSymbol := []
  table : List StoredSepSymbol := []
  request : List StoredSepSymbol := []
  answer : List StoredSepSymbol := []
  savedHeader : List StoredSepSymbol := []
  archive : List StoredSepSymbol := []

private def storedSepGet (words : StoredSepWords) : StoredSepPort → List StoredSepSymbol
  | .input => words.input
  | .table => words.table
  | .request => words.request
  | .answer => words.answer
  | .header => words.savedHeader
  | .archive => words.archive

private def storedSepPut (words : StoredSepWords) (port : StoredSepPort) (data : List StoredSepSymbol) : StoredSepWords :=
  match port with
  | .input => {words with input := data}
  | .table => {words with table := data}
  | .request => {words with request := data}
  | .answer => {words with answer := data}
  | .header => {words with savedHeader := data}
  | .archive => {words with archive := data}

private def storedSepTapes (words : StoredSepWords) (i : Fin 52) : List StoredSepSymbol :=
  if i = 11 then words.input else if i = 12 then words.table else if i = 19 then words.request else if i = 0 then words.answer
  else if i = 50 then words.savedHeader else if i = 51 then words.archive else []

private def storedSepCfg (label : Option StoredSepLabel) (words : StoredSepWords) : steinerUnaryWeightedStoredSeparatorMachine.Cfg :=
  ⟨label,storedSepInitial,storedSepTapes words⟩

private abbrev StoredSepRun (a b : steinerUnaryWeightedStoredSeparatorMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedStoredSeparatorMachine.step a (some b) time

private def storedSepOne {a b : steinerUnaryWeightedStoredSeparatorMachine.Cfg}
    (step : steinerUnaryWeightedStoredSeparatorMachine.step a = some b) : StoredSepRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def storedSepThen {a b c : steinerUnaryWeightedStoredSeparatorMachine.Cfg} {x y : ℕ}
    (first : StoredSepRun a b x) (second : StoredSepRun b c y) : StoredSepRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def storedSepWithin {a b : steinerUnaryWeightedStoredSeparatorMachine.Cfg} {x y : ℕ}
    (run : StoredSepRun a b x) (fits : x ≤ y) : StoredSepRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem storedSepTapeRead (words : StoredSepWords) (port : StoredSepPort) :
    storedSepTapes words (storedSepSlot port) = storedSepGet words port := by
  cases port <;> rfl

private theorem storedSepTapeWrite (words : StoredSepWords) (port : StoredSepPort) (data : List StoredSepSymbol) :
    Function.update (storedSepTapes words) (storedSepSlot port) data =
      storedSepTapes (storedSepPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem storedSepGetPut (words : StoredSepWords) (port read : StoredSepPort) (data : List StoredSepSymbol) :
    storedSepGet (storedSepPut words port data) read = if read = port then data else storedSepGet words read := by
  cases port <;> cases read <;> rfl

private theorem storedSepPutPut (words : StoredSepWords) (port : StoredSepPort)
    (first second : List StoredSepSymbol) :
    storedSepPut (storedSepPut words port first) port second = storedSepPut words port second := by
  cases port <;> rfl

private theorem storedSepWordsEq {a b : StoredSepWords} (equal : ∀ port, storedSepGet a port = storedSepGet b port) :
    a = b :=
  StoredSepWords.ext
    (equal .input) (equal .table) (equal .request) (equal .answer) (equal .header) (equal .archive)

private def storedSepPrepend (ports : List StoredSepPort) (data : List StoredSepSymbol)
    (words : StoredSepWords) : StoredSepWords :=
  ports.foldl (fun ws port => storedSepPut ws port (data++storedSepGet ws port)) words

private theorem storedSepPrependRead (ports : List StoredSepPort) (unique : ports.Nodup)
    (data : List StoredSepSymbol) (words : StoredSepWords) (port : StoredSepPort) :
    storedSepGet (storedSepPrepend ports data words) port =
      if port ∈ ports then data++storedSepGet words port else storedSepGet words port := by
  induction ports generalizing words with
  | nil => simp [storedSepPrepend]
  | cons first rest ih =>
    let next := storedSepPut words first (data++storedSepGet words first)
    have separate := List.nodup_cons.mp unique
    change storedSepGet (storedSepPrepend rest data next) port =
      if port ∈ first::rest then data++storedSepGet words port else storedSepGet words port
    rw [ih separate.2,storedSepGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem storedSepPrependEmpty (ports : List StoredSepPort) (unique : ports.Nodup) (words : StoredSepWords) :
    storedSepPrepend ports [] words = words := by
  apply storedSepWordsEq
  intro port
  simp only [storedSepPrependRead ports unique,List.nil_append,ite_self]

private theorem storedSepPrependAppend (ports : List StoredSepPort) (unique : ports.Nodup)
    (first second : List StoredSepSymbol) (words : StoredSepWords) :
    storedSepPrepend ports first (storedSepPrepend ports second words) = storedSepPrepend ports (first++second) words := by
  apply storedSepWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [storedSepPrependRead ports unique,present,List.append_assoc]

private theorem storedSepPrependWrite (ports : List StoredSepPort) (unique : ports.Nodup)
    (part : StoredSepPort) (apart : part ∉ ports) (prefixWord data : List StoredSepSymbol) (words : StoredSepWords) :
    storedSepPrepend ports prefixWord (storedSepPut words part data) =
      storedSepPut (storedSepPrepend ports prefixWord words) part data := by
  apply storedSepWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [storedSepPrependRead ports unique,storedSepGetPut,apart]
  · simp [storedSepPrependRead ports unique,storedSepGetPut,same]

private theorem storedSepKeepStepAux (ports : List StoredSepPort) (symbol : StoredSepSymbol)
    (rest : StoredSepCode) (words : StoredSepWords) :
    TM2.stepAux (storedSepKeep ports rest)
        (some symbol,StoredSepTable.initialState,StoredSepCut.initialState)
        (storedSepTapes words) =
      TM2.stepAux rest
        (some symbol,StoredSepTable.initialState,StoredSepCut.initialState)
        (storedSepTapes (storedSepPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (storedSepKeep ports rest) _ (Function.update (storedSepTapes words) (storedSepSlot port)
        (symbol::storedSepTapes words (storedSepSlot port))) = _
    rw [storedSepTapeRead,storedSepTapeWrite]
    exact ih _

private theorem storedSepMoveUnique (part : StoredSepMove) : (storedSepDestination part).Nodup := by
  cases part <;> decide +revert

private theorem storedSepMoveApart (part : StoredSepMove) : storedSepSource part ∉ storedSepDestination part := by
  cases part <;> decide +revert

private theorem storedSepMoveOne (part : StoredSepMove) (symbol : StoredSepSymbol) (tail : List StoredSepSymbol)
    (words : StoredSepWords) :
    steinerUnaryWeightedStoredSeparatorMachine.step
      (storedSepCfg (some (.move part)) (storedSepPut words (storedSepSource part) (symbol::tail))) =
      some (storedSepCfg (some (.move part))
        (storedSepPut (storedSepPrepend (storedSepDestination part) [symbol] words) (storedSepSource part) tail)) := by
  change some (TM2.stepAux (storedSepProgram (.move part)) storedSepInitial
    (storedSepTapes (storedSepPut words (storedSepSource part) (symbol::tail)))) = _
  simp only [storedSepProgram,storedSepPop,TM2.stepAux,storedSepTapeRead,storedSepGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,storedSepTapeWrite,storedSepPutPut]
  rw [storedSepKeepStepAux,storedSepPrependWrite _ (storedSepMoveUnique part) _ (storedSepMoveApart part)]
  rfl

private theorem storedSepMoveLast (part : StoredSepMove) (words : StoredSepWords) :
    steinerUnaryWeightedStoredSeparatorMachine.step
      (storedSepCfg (some (.move part)) (storedSepPut words (storedSepSource part) [])) =
      some (storedSepCfg (storedSepAfter part) (storedSepPut words (storedSepSource part) [])) := by
  change some (TM2.stepAux (storedSepProgram (.move part)) storedSepInitial
    (storedSepTapes (storedSepPut words (storedSepSource part) []))) = _
  simp only [storedSepProgram,storedSepPop,TM2.stepAux,storedSepTapeRead,storedSepGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,storedSepTapeWrite,storedSepPutPut]
  cases storedSepAfter part <;> rfl

private def storedSepMove (part : StoredSepMove) (word : List StoredSepSymbol) (words : StoredSepWords) :
    StoredSepRun (storedSepCfg (some (.move part)) (storedSepPut words (storedSepSource part) word))
      (storedSepCfg (storedSepAfter part) (storedSepPut
        (storedSepPrepend (storedSepDestination part) word.reverse words) (storedSepSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,storedSepPrependEmpty _ (storedSepMoveUnique part)]
    exact storedSepOne (storedSepMoveLast part words)
  | cons symbol word ih =>
    have first := storedSepOne (storedSepMoveOne part symbol word words)
    have all := storedSepThen first (ih (storedSepPrepend (storedSepDestination part) [symbol] words))
    rw [storedSepPrependAppend _ (storedSepMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem storedSepInit (word : List StoredSepSymbol) :
    initList steinerUnaryWeightedStoredSeparatorMachine word = storedSepCfg (some .header) {input := word} := by
  apply congrArg (fun stk : Fin 52 → List StoredSepSymbol =>
    (⟨some .header,storedSepInitial,stk⟩ : steinerUnaryWeightedStoredSeparatorMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem storedSepHalt (word : List StoredSepSymbol) :
    haltList steinerUnaryWeightedStoredSeparatorMachine word = storedSepCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 52 → List StoredSepSymbol =>
    (⟨none,storedSepInitial,stk⟩ : steinerUnaryWeightedStoredSeparatorMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem storedSepReadOne (symbol : StoredSepSymbol) (tail : List StoredSepSymbol)
    (words : StoredSepWords) (different : symbol ≠ storedSepMark) :
    steinerUnaryWeightedStoredSeparatorMachine.step (storedSepCfg (some .header) {words with input := symbol::tail}) =
      some (storedSepCfg (some .header) {words with input := tail,savedHeader := symbol::words.savedHeader}) := by
  change some (TM2.stepAux (storedSepProgram .header) storedSepInitial
    (storedSepTapes {words with input := symbol::tail})) = _
  simp only [storedSepProgram,storedSepPop,TM2.stepAux,storedSepTapeRead,storedSepGet,storedSepTapeWrite,
    storedSepPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,storedSepIsMark_false different,
    Bool.cond_false]
  rw [storedSepKeepStepAux]
  rfl

private theorem storedSepEndPrefix (remaining : List StoredSepSymbol) (words : StoredSepWords) :
    steinerUnaryWeightedStoredSeparatorMachine.step (storedSepCfg (some .header) {words with input := storedSepMark::remaining}) =
      some (storedSepCfg (some storedSepTableStart) {words with input := remaining}) := by
  change some (⟨some storedSepTableStart,storedSepInitial,Function.update
    (storedSepTapes {words with input := storedSepMark::remaining}) (storedSepSlot .input) remaining⟩ :
    steinerUnaryWeightedStoredSeparatorMachine.Cfg) = _
  rw [storedSepTapeWrite]
  rfl

private def storedSepScan (keys remaining : List StoredSepSymbol) (words : StoredSepWords)
    (safe : ∀ s ∈ keys, s ≠ storedSepMark) :
    StoredSepRun (storedSepCfg (some .header) {words with input := keys++storedSepMark::remaining})
      (storedSepCfg (some storedSepTableStart) {words with input := remaining,savedHeader := keys.reverse++words.savedHeader})
      (keys.length+1) := by
  induction keys generalizing words with
  | nil => exact storedSepOne (storedSepEndPrefix remaining words)
  | cons symbol keys ih =>
    have first := storedSepOne (storedSepReadOne symbol (keys++storedSepMark::remaining) words
      (safe symbol List.mem_cons_self))
    have rest := ih {words with savedHeader := symbol::words.savedHeader}
      (fun s present => safe s (List.mem_cons_of_mem _ present))
    have both := storedSepThen first rest
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    apply storedSepWithin both
    omega

private def storedSepPrepare (keys packets : List StoredSepSymbol) (safe : ∀ s ∈ keys, s ≠ storedSepMark) :
    StoredSepRun (initList steinerUnaryWeightedStoredSeparatorMachine (keys++storedSepMark::packets))
      (storedSepCfg (some storedSepTableStart) {savedHeader := keys.reverse,input := packets}) (keys.length+1) := by
  rw [storedSepInit]
  simpa only [List.append_nil] using storedSepScan keys packets {} safe

private theorem storedSepSafe (raw : List SteinerWeightedCapacityTableSymbol) :
    ∀ s ∈ storedSepWrap raw, s ≠ storedSepMark := by
  intro s present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private theorem storedSepUnused (keys : List StoredSepSymbol) (i : Fin 52) (below : i.val < 50) :
    storedSepTapes {savedHeader := keys.reverse} i = [] := by
  have apart : i ≠ (50 : Fin 52) := by
    intro same
    rw [same] at below
    omega
  simp [storedSepTapes,apart]

private theorem storedSepBoundary {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 52) (below : ∀ i, (slot i).val < 50)
    (tag : StackMachineTag A StoredSepSymbol L StoredSepLabel R StoredSepRegister) (returnTo label : StoredSepLabel)
    (keys : List StoredSepSymbol) (port : Fin k) (hostPort : StoredSepPort) (agrees : slot port = storedSepSlot hostPort)
    (data : List A) (cfg : TM2.Cfg (fun _ : Fin k => A) L R)
    (atLabel : (tag.returningConfiguration returnTo cfg).l = some label) (atRegister : tag.writeRegister cfg.var = storedSepInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then data else []) :
    StackIndexEmbedding.mountedReturn slot tag returnTo (storedSepTapes {savedHeader := keys.reverse}) cfg =
      storedSepCfg (some label) (storedSepPut {savedHeader := keys.reverse} hostPort (data.map tag.writeSymbol)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton slot tag returnTo _
    (fun i => storedSepUnused keys _ (below i)) cfg port data label _ atLabel atRegister atTapes,agrees,storedSepTapeWrite]
  rfl

private noncomputable def storedSepRunTable (keys : List StoredSepSymbol) {input output : List SteinerWeightedCapacityTableSymbol}
    {time : ℕ} (run : TM2OutputsInTime StoredSepTable input (some output) time) :
    StoredSepRun (storedSepCfg (some storedSepTableStart) {input := storedSepWrap input,savedHeader := keys.reverse})
      (storedSepCfg (some (.move .parkTable)) {table := storedSepWrap output,savedHeader := keys.reverse}) time := by
  let ret : StoredSepLabel := .move .parkTable
  have below (i : Fin 17) : (storedSepTableSlots i).val < 50 := i.isLt.trans_le (by decide)
  have first := storedSepBoundary storedSepTableSlots below storedSepTableTag ret storedSepTableStart
    keys 11 .input rfl input (initList StoredSepTable input) rfl rfl (fun _ => rfl)
  have last := storedSepBoundary storedSepTableSlots below storedSepTableTag ret ret
    keys 12 .table rfl output (haltList StoredSepTable output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run storedSepTableSlots storedSepTableTag ret
    (storedSepTapes {savedHeader := keys.reverse}) (base := StoredSepTable.m) (host := storedSepProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private def storedSepTransfer (keys table : List StoredSepSymbol) :
    StoredSepRun (storedSepCfg (some (.move .parkTable)) {table := table,savedHeader := keys.reverse})
      (storedSepCfg (some storedSepCutStart) {request := keys++table}) (keys.length+2*table.length+3) := by
  have park := storedSepMove .parkTable table {savedHeader := keys.reverse}
  have replay := storedSepMove .feedTable table.reverse {savedHeader := keys.reverse}
  have query := storedSepMove .feedHeader keys.reverse {request := table}
  simp only [storedSepSource,storedSepDestination,storedSepAfter,storedSepPut,storedSepGet,storedSepPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park replay query
  apply storedSepWithin (storedSepThen (storedSepThen park replay) query)
  omega

private noncomputable def storedSepRunCut {input output : List SteinerWeightedCapacityTableSymbol} {time : ℕ}
    (run : TM2OutputsInTime StoredSepCut input (some output) time) :
    StoredSepRun (storedSepCfg (some storedSepCutStart) {request := storedSepWrap input})
      (haltList steinerUnaryWeightedStoredSeparatorMachine (storedSepWrap output)) (time+1) := by
  have below (i : Fin 50) : (storedSepCutSlots i).val < 50 := i.isLt
  have first := storedSepBoundary storedSepCutSlots below storedSepCutTag .done storedSepCutStart
    [] 19 .request rfl input (initList StoredSepCut input) rfl rfl (fun _ => rfl)
  have last := storedSepBoundary storedSepCutSlots below storedSepCutTag .done .done
    [] 0 .answer rfl output (haltList StoredSepCut output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run storedSepCutSlots storedSepCutTag .done
    (storedSepTapes {}) (base := StoredSepCut.m) (host := storedSepProgram) (fun _ => rfl) run
  simp only [List.reverse_nil] at first last
  rw [first,last] at lifted
  have stop : StoredSepRun (storedSepCfg (some .done) {answer := storedSepWrap output})
      (haltList steinerUnaryWeightedStoredSeparatorMachine (storedSepWrap output)) 1 := by
    rw [storedSepHalt]
    exact storedSepOne rfl
  exact storedSepThen lifted stop

private theorem storedSepClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b le
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

/-- The ordinary separator's full frame fits in this quadratic budget from the compact frame. -/
def steinerUnaryWeightedStoredSeparatorFrameBudget (size : ℕ) : ℕ := size*(2*size+7)

/-- Reconstruct the packet stream, then run separation on the resulting full frame. -/
noncomputable def steinerUnaryWeightedStoredSeparatorTime (size : ℕ) : ℕ :=
  let restored := steinerUnaryWeightedStoredSeparatorFrameBudget size
  steinerUnaryWeightedCapacityPacketsMachine_polytime.time.eval size+
    steinerUnaryWeightedSeparatorMachine_polytime.time.eval restored+2*restored+6

/-- Separate on the current stored weighted table with the exact ordered cut of the original machine. -/
noncomputable def steinerUnaryWeightedStoredSeparatorMachine_run {n : ℕ} (arcs free : List (Fin n × Fin n))
    (ceiling : List Bool) (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    let input := encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling rows source target supply
    TM2OutputsInTime steinerUnaryWeightedStoredSeparatorMachine input (some (steinerUnaryWeightedStoredSeparatorAnswer
      arcs free ceiling rows source target supply)) (steinerUnaryWeightedStoredSeparatorTime input.length) := by
  let header := encodeSteinerUnaryWeightedSeparator arcs free ceiling [] source target supply
  let H := storedSepWrap header
  let I := encodeSteinerUnaryWeightedCapacityPackets free ceiling supply rows
  let P := steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows
  let Q := encodeSteinerUnaryWeightedSeparator arcs free ceiling rows source target supply
  let O := steinerUnaryWeightedSeparatorAnswer arcs free ceiling rows source target supply
  let X := (encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling rows source target supply).length
  let Y := steinerUnaryWeightedStoredSeparatorFrameBudget X
  let p := steinerUnaryWeightedCapacityPacketsMachine_polytime.time
  let q := steinerUnaryWeightedSeparatorMachine_polytime.time
  have dimension : X = header.length+I.length+1 := by
    change (H++storedSepMark::storedSepWrap I).length = _
    simp only [H,storedSepWrap,List.length_append,List.length_cons,List.length_map]
    omega
  have frame : Q = header++P := encodeSteinerUnaryWeightedSeparator_packets arcs free ceiling rows source target supply
  have inputFits : I.length ≤ X := by omega
  have outFits := steinerUnaryWeightedCapacityPacketsAnswer_length_le free ceiling supply rows
  change P.length ≤ I.length*(2*I.length+6) at outFits
  have packetFits : P.length ≤ X*(2*X+6) := outFits.trans
    (Nat.mul_le_mul inputFits (Nat.add_le_add_right (Nat.mul_le_mul_left 2 inputFits) 6))
  have frameFits : header.length+P.length ≤ Y := by
    have total := Nat.add_le_add (show header.length ≤ X by omega) packetFits
    apply total.trans
    change X+X*(2*X+6) ≤ X*(2*X+7)
    have area : 2*X+7 = (2*X+6)+1 := by omega
    rw [area]
    exact (Nat.add_comm X _).le.trans (Nat.mul_succ X (2*X+6)).symm.le
  have queryFits : Q.length ≤ Y := by rw [frame,List.length_append]; exact frameFits
  have first := storedSepPrepare H (storedSepWrap I) (storedSepSafe header)
  have table : TM2OutputsInTime StoredSepTable I (some P) (p.eval I.length) := by
    have exact := steinerUnaryWeightedCapacityPacketsMachine_polytime.outputsFun ⟨n,free,ceiling,supply,rows⟩
    change TM2OutputsInTime StoredSepTable (I.map id) (some (P.map id)) (p.eval I.length) at exact
    simpa only [List.map_id] using exact
  have restore := storedSepTransfer H (storedSepWrap P)
  have cut : TM2OutputsInTime StoredSepCut Q (some O) (q.eval Q.length) := by
    have exact := steinerUnaryWeightedSeparatorMachine_polytime.outputsFun ⟨n,arcs,free,ceiling,rows,source,target,supply⟩
    change TM2OutputsInTime StoredSepCut (Q.map id) (some (O.map id)) (q.eval Q.length) at exact
    simpa only [List.map_id] using exact
  have last := storedSepRunCut cut
  have staged : storedSepWrap Q = H++storedSepWrap P := by rw [frame]; exact List.map_append
  rw [staged] at last
  have run := storedSepThen (storedSepThen (storedSepThen first (storedSepRunTable H table)) restore) last
  have pBound := storedSepClockMono p inputFits
  have qBound := storedSepClockMono q queryFits
  change p.eval I.length ≤ p.eval X at pBound
  change q.eval Q.length ≤ q.eval Y at qBound
  dsimp only
  apply storedSepWithin run
  change H.length+1+p.eval I.length+(H.length+2*(storedSepWrap P).length+3)+(q.eval Q.length+1) ≤ p.eval X+q.eval Y+2*Y+6
  simp only [H,storedSepWrap,List.length_map]
  omega

/-- The stored-table separator has a uniform native polynomial bound in its compact input. -/
noncomputable def steinerUnaryWeightedStoredSeparatorMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List Bool × List (BinaryWeightedPairRow (Fin n)) ×
          Fin n × Fin n × ℕ =>
        match request with
        | ⟨_,arcs,free,ceiling,rows,source,target,supply⟩ =>
          encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling rows source target supply)
      id (fun request => match request with
        | ⟨_,arcs,free,ceiling,rows,source,target,supply⟩ =>
          steinerUnaryWeightedStoredSeparatorAnswer arcs free ceiling rows source target supply) where
  tm := steinerUnaryWeightedStoredSeparatorMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let restored : Polynomial ℕ := Polynomial.X*(Polynomial.C 2*Polynomial.X+Polynomial.C 7)
    steinerUnaryWeightedCapacityPacketsMachine_polytime.time+
      steinerUnaryWeightedSeparatorMachine_polytime.time.comp restored+Polynomial.C 2*restored+Polynomial.C 6
  outputsFun request := by
    rcases request with ⟨n,arcs,free,ceiling,rows,source,target,supply⟩
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,steinerUnaryWeightedStoredSeparatorTime,steinerUnaryWeightedStoredSeparatorFrameBudget] using
      steinerUnaryWeightedStoredSeparatorMachine_run arcs free ceiling rows source target supply

end OnlineReachabilityPreservers
