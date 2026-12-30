import OnlineReachabilityPreservers.SteinerUnaryWeightedCapacityRowMachine
import OnlineReachabilityPreservers.SteinerUnaryWeightedCapacityStateMachine

/-! Turn a compact stored weighted state into the exact native capacity-row request. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CapacityFrameSymbol := SteinerGraphSeedStartSymbol
private def capacityFrameMark : CapacityFrameSymbol := Sum.inl ()
/-- Embed the alignment words in the native graph alphabet. -/
def steinerWeightedCapacityFrameSymbol : SteinerAlignmentSymbol → CapacityFrameSymbol
  | .inl word => steinerGraphSeedWordSymbol word
  | .inr (false,bit) => Sum.inr (Sum.inl bit)
  | .inr (true,bit) => Sum.inr (Sum.inr (Sum.inl bit))

/-- Read an embedded alignment symbol. -/
def steinerWeightedCapacityFrameAlignment : CapacityFrameSymbol → Option SteinerAlignmentSymbol
  | Sum.inl () => none
  | Sum.inr (Sum.inl bit) => some (.inr (false,bit))
  | Sum.inr (Sum.inr (Sum.inl bit)) => some (.inr (true,bit))
  | Sum.inr (Sum.inr (Sum.inr word)) => some (.inl word)

/-- An embedded symbol is read back exactly. -/
theorem steinerWeightedCapacityFrameAlignment_symbol (symbol : SteinerAlignmentSymbol) : steinerWeightedCapacityFrameAlignment (steinerWeightedCapacityFrameSymbol symbol) = some symbol := by
  cases symbol with
  | inl bit => rfl
  | inr pair => rcases pair with ⟨tag,bit⟩; cases tag <;> rfl

private def capacityFrameCellMark : SteinerAlignmentSymbol := Sum.inr (false,false)
private def capacityFrameStateMark : CapacityFrameSymbol := steinerWeightedCapacityFrameSymbol (Sum.inr (true,true))

private theorem capacityFrameKeys {n : ℕ} (arcs : List (Fin n × Fin n)) :
    ((encodeSteinerUnaryArcRows (arcs.map steinerUnaryArcValues)).map Sum.inl).map steinerWeightedCapacityFrameSymbol =
      encodeSteinerUnaryCutRowStream arcs := by
  simp only [List.map_map,Function.comp_def]
  rfl

/-- The shared tail of the membership query and the exact free capacity word. -/
def encodeSteinerUnaryWeightedCapacityAttachments {n : ℕ} (free : List (Fin n × Fin n))
    (ceiling : List Bool) : List SteinerGraphSeedStartSymbol :=
  encodeSteinerUnaryCutRowStream free++steinerWeightedCapacityFrameSymbol capacityFrameCellMark::
    ((encodeSteinerAlignmentWord ceiling).map steinerWeightedCapacityFrameSymbol++[steinerWeightedCapacityFrameSymbol capacityFrameCellMark])

/-- A capacity row concatenates two copies of its ordered key and the exact data suffixes. -/
theorem encodeSteinerUnaryWeightedCapacityRow_components {n : ℕ} (free : List (Fin n × Fin n))
    (ceiling : List Bool) (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    let K := encodeSteinerUnaryCutRowStream [row.arc]
    let F := encodeSteinerUnaryWeightedCapacityAttachments free ceiling
    let P := (steinerWeightedCapacityStateTail supply row.paid).map steinerWeightedCapacityFrameSymbol
    encodeSteinerUnaryWeightedCapacityRow free ceiling supply row = K++capacityFrameMark::(K++(F++P)) := by
  let K := encodeSteinerUnaryCutRowStream [row.arc]
  let request : SteinerUnaryArcQuery := (steinerUnaryArcValues row.arc,free.map steinerUnaryArcValues)
  let tail := steinerWeightedCapacityStateTail supply row.paid
  let words := encodeSteinerAlignmentWord ceiling
  let M := capacityFrameCellMark
  change K++capacityFrameMark::(((encodeSteinerUnaryArcQuery request).map Sum.inl++M::(words++M::tail)).map steinerWeightedCapacityFrameSymbol) = _
  unfold request
  rw [encodeSteinerUnaryArcQuery_append]
  simp only [List.map_append,List.map_cons]
  have head : ((encodeSteinerUnaryArcRows [steinerUnaryArcValues row.arc]).map Sum.inl).map steinerWeightedCapacityFrameSymbol = K :=
    capacityFrameKeys [row.arc]
  rw [head,capacityFrameKeys]
  simp only [encodeSteinerUnaryWeightedCapacityAttachments,List.append_assoc,List.cons_append,List.nil_append,K,M,words,tail]

/-- Supply the shared free suffix and one compact weighted row with its unary budget. -/
def encodeSteinerUnaryWeightedCapacityFrame {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) : List SteinerGraphSeedStartSymbol :=
  encodeSteinerUnaryWeightedCapacityAttachments free ceiling++capacityFrameMark::
    (encodeSteinerUnaryWeightedCapacityState supply row).map steinerWeightedCapacityFrameSymbol

private abbrev CapacityFrameChild := steinerUnaryWeightedCapacityStateMachine
private instance : Fintype CapacityFrameChild.Λ := CapacityFrameChild.ΛFin
private instance : Fintype CapacityFrameChild.σ := CapacityFrameChild.σFin

private inductive CapacityFrameField where
  | attachments | key
  deriving DecidableEq

private instance : Fintype CapacityFrameField where
  elems := {.attachments,.key}
  complete := by intro field; cases field <;> simp

private inductive CapacityFrameMove where
  | parkTail | restoreTail | feedAttachments | feedQueryKey | feedOriginalKey
  deriving DecidableEq

private instance : Fintype CapacityFrameMove where
  elems := {.parkTail,.restoreTail,.feedAttachments,.feedQueryKey,.feedOriginalKey}
  complete := by intro part; cases part <;> simp

private inductive CapacityFrameLabel where
  | read (field : CapacityFrameField) | move (part : CapacityFrameMove) | mark | child (label : CapacityFrameChild.Λ)
  deriving Fintype

private inductive CapacityFramePort where
  | input | reply | answer | attachments | originalKey | queryKey | staged
  deriving DecidableEq

private def capacityFrameSlot : CapacityFramePort → Fin 11
  | .input => 0
  | .reply => 1
  | .answer => 6
  | .attachments => 7
  | .originalKey => 8
  | .queryKey => 9
  | .staged => 10

private abbrev CapacityFrameRegister := Option CapacityFrameSymbol × CapacityFrameChild.σ
private abbrev CapacityFrameCode := StackMachineTag.Program (Fin 11) CapacityFrameSymbol CapacityFrameLabel CapacityFrameRegister

private def capacityFrameInitial : CapacityFrameRegister := (none,CapacityFrameChild.initialState)
private def capacityFrameNext (label : CapacityFrameLabel) : CapacityFrameCode := load (fun _ => capacityFrameInitial) (goto fun _ => label)
private def capacityFrameStop : CapacityFrameCode := load (fun _ => capacityFrameInitial) halt
private def capacityFramePop (port : CapacityFramePort) (rest : CapacityFrameCode) : CapacityFrameCode :=
  pop (capacityFrameSlot port) (fun _ s => (s,CapacityFrameChild.initialState)) rest
private def capacityFrameKeep (ports : List CapacityFramePort) (rest : CapacityFrameCode) : CapacityFrameCode :=
  ports.foldr (fun port code => push (capacityFrameSlot port) (fun r => r.1.getD capacityFrameMark) code) rest

private def capacityFrameChildStart : CapacityFrameLabel := .child CapacityFrameChild.main

private def capacityFrameReadSource : CapacityFrameField → CapacityFramePort
  | .attachments => .input
  | .key => .reply

private def capacityFrameReadRest : CapacityFrameField → List CapacityFramePort
  | .attachments => [.attachments]
  | .key => [.originalKey,.queryKey]

private def capacityFrameReadEnd : CapacityFrameField → CapacityFrameSymbol
  | .attachments => capacityFrameMark
  | .key => capacityFrameStateMark

private def capacityFrameReadNext : CapacityFrameField → CapacityFrameLabel
  | .attachments => capacityFrameChildStart
  | .key => .move .parkTail

private def capacityFrameSource : CapacityFrameMove → CapacityFramePort
  | .parkTail => .reply
  | .restoreTail => .staged
  | .feedAttachments => .attachments
  | .feedQueryKey => .queryKey
  | .feedOriginalKey => .originalKey

private def capacityFrameDestination : CapacityFrameMove → List CapacityFramePort
  | .parkTail => [.staged]
  | .restoreTail | .feedAttachments | .feedQueryKey | .feedOriginalKey => [.answer]

private def capacityFrameAfter : CapacityFrameMove → Option CapacityFrameLabel
  | .parkTail => some (.move .restoreTail)
  | .restoreTail => some (.move .feedAttachments)
  | .feedAttachments => some (.move .feedQueryKey)
  | .feedQueryKey => some .mark
  | .feedOriginalKey => none

private def capacityFrameTag :
    StackMachineTag SteinerAlignmentSymbol CapacityFrameSymbol CapacityFrameChild.Λ CapacityFrameLabel CapacityFrameChild.σ CapacityFrameRegister where
  writeSymbol := steinerWeightedCapacityFrameSymbol
  readSymbol := steinerWeightedCapacityFrameAlignment
  writeRegister r := (none,r)
  readRegister r := r.2
  writeLabel := .child
  read_written_symbol := steinerWeightedCapacityFrameAlignment_symbol
  read_written_register _ := rfl

private def capacityFrameSlots : Fin 6 ↪ Fin 11 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) same)

private def capacityFrameProgram : CapacityFrameLabel → CapacityFrameCode
  | .read field => capacityFramePop (capacityFrameReadSource field) <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some (capacityFrameReadEnd field)))
          (capacityFrameNext (capacityFrameReadNext field))
          (capacityFrameKeep (capacityFrameReadRest field) (capacityFrameNext (.read field))))
        capacityFrameStop
  | .move part => capacityFramePop (capacityFrameSource part) <|
      branch (fun r => r.1.isSome) (capacityFrameKeep (capacityFrameDestination part) (capacityFrameNext (.move part)))
        ((capacityFrameAfter part).elim capacityFrameStop capacityFrameNext)
  | .mark => push (capacityFrameSlot .answer) (fun _ => capacityFrameMark) (capacityFrameNext (.move .feedOriginalKey))
  | .child label => StackIndexEmbedding.statement capacityFrameSlots
      (capacityFrameTag.returningStatement (.read .key) (CapacityFrameChild.m label))

/-- Assemble the capacity request from a single compact current row. -/
abbrev steinerUnaryWeightedCapacityFrameMachine : FinTM2 where
  K := Fin 11
  k₀ := 0
  k₁ := 6
  Γ _ := CapacityFrameSymbol
  Λ := CapacityFrameLabel
  main := .read .attachments
  σ := CapacityFrameRegister
  initialState := capacityFrameInitial
  m := capacityFrameProgram

@[ext]
private structure CapacityFrameWords where
  input : List CapacityFrameSymbol := []
  reply : List CapacityFrameSymbol := []
  answer : List CapacityFrameSymbol := []
  attachments : List CapacityFrameSymbol := []
  originalKey : List CapacityFrameSymbol := []
  queryKey : List CapacityFrameSymbol := []
  staged : List CapacityFrameSymbol := []

private def capacityFrameGet (words : CapacityFrameWords) : CapacityFramePort → List CapacityFrameSymbol
  | .input => words.input
  | .reply => words.reply
  | .answer => words.answer
  | .attachments => words.attachments
  | .originalKey => words.originalKey
  | .queryKey => words.queryKey
  | .staged => words.staged

private def capacityFramePut (words : CapacityFrameWords) (port : CapacityFramePort) (data : List CapacityFrameSymbol) : CapacityFrameWords :=
  match port with
  | .input => {words with input := data}
  | .reply => {words with reply := data}
  | .answer => {words with answer := data}
  | .attachments => {words with attachments := data}
  | .originalKey => {words with originalKey := data}
  | .queryKey => {words with queryKey := data}
  | .staged => {words with staged := data}

private def capacityFrameTapes (words : CapacityFrameWords) (i : Fin 11) : List CapacityFrameSymbol :=
  if i = 0 then words.input else if i = 1 then words.reply else if i = 6 then words.answer else
  if i = 7 then words.attachments else if i = 8 then words.originalKey else if i = 9 then words.queryKey else
  if i = 10 then words.staged else []

private def capacityFrameCfg (label : Option CapacityFrameLabel) (words : CapacityFrameWords) : steinerUnaryWeightedCapacityFrameMachine.Cfg :=
  ⟨label,capacityFrameInitial,capacityFrameTapes words⟩
private abbrev CapacityFrameRun (a b : steinerUnaryWeightedCapacityFrameMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedCapacityFrameMachine.step a (some b) time

private def capacityFrameOne {a b : steinerUnaryWeightedCapacityFrameMachine.Cfg}
    (step : steinerUnaryWeightedCapacityFrameMachine.step a = some b) : CapacityFrameRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def capacityFrameThen {a b c : steinerUnaryWeightedCapacityFrameMachine.Cfg} {x y : ℕ}
    (first : CapacityFrameRun a b x) (second : CapacityFrameRun b c y) : CapacityFrameRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def capacityFrameWithin {a b : steinerUnaryWeightedCapacityFrameMachine.Cfg} {x y : ℕ}
    (run : CapacityFrameRun a b x) (fits : x ≤ y) : CapacityFrameRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem capacityFrameTapeRead (words : CapacityFrameWords) (port : CapacityFramePort) :
    capacityFrameTapes words (capacityFrameSlot port) = capacityFrameGet words port := by
  cases port <;> rfl

private theorem capacityFrameTapeWrite (words : CapacityFrameWords) (port : CapacityFramePort) (data : List CapacityFrameSymbol) :
    Function.update (capacityFrameTapes words) (capacityFrameSlot port) data =
      capacityFrameTapes (capacityFramePut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem capacityFrameGetPut (words : CapacityFrameWords) (port read : CapacityFramePort) (data : List CapacityFrameSymbol) :
    capacityFrameGet (capacityFramePut words port data) read = if read = port then data else capacityFrameGet words read := by
  cases port <;> cases read <;> rfl

private theorem capacityFramePutPut (words : CapacityFrameWords) (port : CapacityFramePort)
    (first second : List CapacityFrameSymbol) :
    capacityFramePut (capacityFramePut words port first) port second = capacityFramePut words port second := by
  cases port <;> rfl

private theorem capacityFrameWordsEq {a b : CapacityFrameWords} (equal : ∀ port, capacityFrameGet a port = capacityFrameGet b port) :
    a = b :=
  CapacityFrameWords.ext
    (equal .input) (equal .reply) (equal .answer) (equal .attachments) (equal .originalKey) (equal .queryKey) (equal .staged)

private def capacityFramePrepend (ports : List CapacityFramePort) (data : List CapacityFrameSymbol)
    (words : CapacityFrameWords) : CapacityFrameWords :=
  ports.foldl (fun ws port => capacityFramePut ws port (data++capacityFrameGet ws port)) words

private theorem capacityFramePrependRead (ports : List CapacityFramePort) (unique : ports.Nodup)
    (data : List CapacityFrameSymbol) (words : CapacityFrameWords) (port : CapacityFramePort) :
    capacityFrameGet (capacityFramePrepend ports data words) port =
      if port ∈ ports then data++capacityFrameGet words port else capacityFrameGet words port := by
  induction ports generalizing words with
  | nil => simp [capacityFramePrepend]
  | cons first rest ih =>
    let next := capacityFramePut words first (data++capacityFrameGet words first)
    have separate := List.nodup_cons.mp unique
    change capacityFrameGet (capacityFramePrepend rest data next) port =
      if port ∈ first::rest then data++capacityFrameGet words port else capacityFrameGet words port
    rw [ih separate.2,capacityFrameGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem capacityFramePrependEmpty (ports : List CapacityFramePort) (unique : ports.Nodup) (words : CapacityFrameWords) :
    capacityFramePrepend ports [] words = words := by
  apply capacityFrameWordsEq
  intro port
  simp only [capacityFramePrependRead ports unique,List.nil_append,ite_self]

private theorem capacityFramePrependAppend (ports : List CapacityFramePort) (unique : ports.Nodup)
    (first second : List CapacityFrameSymbol) (words : CapacityFrameWords) :
    capacityFramePrepend ports first (capacityFramePrepend ports second words) = capacityFramePrepend ports (first++second) words := by
  apply capacityFrameWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [capacityFramePrependRead ports unique,present,List.append_assoc]

private theorem capacityFramePrependWrite (ports : List CapacityFramePort) (unique : ports.Nodup)
    (part : CapacityFramePort) (apart : part ∉ ports) (prefixWord data : List CapacityFrameSymbol) (words : CapacityFrameWords) :
    capacityFramePrepend ports prefixWord (capacityFramePut words part data) =
      capacityFramePut (capacityFramePrepend ports prefixWord words) part data := by
  apply capacityFrameWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [capacityFramePrependRead ports unique,capacityFrameGetPut,apart]
  · simp [capacityFramePrependRead ports unique,capacityFrameGetPut,same]

private theorem capacityFrameKeepStepAux (ports : List CapacityFramePort) (symbol : CapacityFrameSymbol)
    (rest : CapacityFrameCode) (words : CapacityFrameWords) :
    TM2.stepAux (capacityFrameKeep ports rest)
        (some symbol,CapacityFrameChild.initialState)
        (capacityFrameTapes words) =
      TM2.stepAux rest
        (some symbol,CapacityFrameChild.initialState)
        (capacityFrameTapes (capacityFramePrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (capacityFrameKeep ports rest) _ (Function.update (capacityFrameTapes words) (capacityFrameSlot port)
        (symbol::capacityFrameTapes words (capacityFrameSlot port))) = _
    rw [capacityFrameTapeRead,capacityFrameTapeWrite]
    exact ih _

private theorem capacityFrameMoveUnique (part : CapacityFrameMove) : (capacityFrameDestination part).Nodup := by
  cases part <;> decide +revert

private theorem capacityFrameMoveApart (part : CapacityFrameMove) : capacityFrameSource part ∉ capacityFrameDestination part := by
  cases part <;> decide +revert

private theorem capacityFrameMoveOne (part : CapacityFrameMove) (symbol : CapacityFrameSymbol) (tail : List CapacityFrameSymbol)
    (words : CapacityFrameWords) :
    steinerUnaryWeightedCapacityFrameMachine.step
      (capacityFrameCfg (some (.move part)) (capacityFramePut words (capacityFrameSource part) (symbol::tail))) =
      some (capacityFrameCfg (some (.move part))
        (capacityFramePut (capacityFramePrepend (capacityFrameDestination part) [symbol] words) (capacityFrameSource part) tail)) := by
  change some (TM2.stepAux (capacityFrameProgram (.move part)) capacityFrameInitial
    (capacityFrameTapes (capacityFramePut words (capacityFrameSource part) (symbol::tail)))) = _
  simp only [capacityFrameProgram,capacityFramePop,TM2.stepAux,capacityFrameTapeRead,capacityFrameGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,capacityFrameTapeWrite,capacityFramePutPut]
  rw [capacityFrameKeepStepAux,capacityFramePrependWrite _ (capacityFrameMoveUnique part) _ (capacityFrameMoveApart part)]
  rfl

private theorem capacityFrameMoveLast (part : CapacityFrameMove) (words : CapacityFrameWords) :
    steinerUnaryWeightedCapacityFrameMachine.step
      (capacityFrameCfg (some (.move part)) (capacityFramePut words (capacityFrameSource part) [])) =
      some (capacityFrameCfg (capacityFrameAfter part) (capacityFramePut words (capacityFrameSource part) [])) := by
  change some (TM2.stepAux (capacityFrameProgram (.move part)) capacityFrameInitial
    (capacityFrameTapes (capacityFramePut words (capacityFrameSource part) []))) = _
  simp only [capacityFrameProgram,capacityFramePop,TM2.stepAux,capacityFrameTapeRead,capacityFrameGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,capacityFrameTapeWrite,capacityFramePutPut]
  cases capacityFrameAfter part <;> rfl

private def capacityFrameMove (part : CapacityFrameMove) (word : List CapacityFrameSymbol) (words : CapacityFrameWords) :
    CapacityFrameRun (capacityFrameCfg (some (.move part)) (capacityFramePut words (capacityFrameSource part) word))
      (capacityFrameCfg (capacityFrameAfter part) (capacityFramePut
        (capacityFramePrepend (capacityFrameDestination part) word.reverse words) (capacityFrameSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,capacityFramePrependEmpty _ (capacityFrameMoveUnique part)]
    exact capacityFrameOne (capacityFrameMoveLast part words)
  | cons symbol word ih =>
    have first := capacityFrameOne (capacityFrameMoveOne part symbol word words)
    have all := capacityFrameThen first (ih (capacityFramePrepend (capacityFrameDestination part) [symbol] words))
    rw [capacityFramePrependAppend _ (capacityFrameMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem capacityFrameInit (word : List CapacityFrameSymbol) :
    initList steinerUnaryWeightedCapacityFrameMachine word = capacityFrameCfg (some (.read .attachments)) {input := word} := by
  apply congrArg (fun stk : Fin 11 → List CapacityFrameSymbol =>
    (⟨some (.read .attachments),capacityFrameInitial,stk⟩ : steinerUnaryWeightedCapacityFrameMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem capacityFrameHalt (word : List CapacityFrameSymbol) :
    haltList steinerUnaryWeightedCapacityFrameMachine word = capacityFrameCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 11 → List CapacityFrameSymbol =>
    (⟨none,capacityFrameInitial,stk⟩ : steinerUnaryWeightedCapacityFrameMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem capacityFrameReadUnique (field : CapacityFrameField) : (capacityFrameReadRest field).Nodup := by
  cases field <;> decide +revert

private theorem capacityFrameReadApart (field : CapacityFrameField) : capacityFrameReadSource field ∉ capacityFrameReadRest field := by
  cases field <;> decide +revert

private theorem capacityFrameReadOne (field : CapacityFrameField) (symbol : CapacityFrameSymbol) (tail : List CapacityFrameSymbol)
    (words : CapacityFrameWords) (body : symbol ≠ capacityFrameReadEnd field) :
    steinerUnaryWeightedCapacityFrameMachine.step (capacityFrameCfg (some (.read field))
        (capacityFramePut words (capacityFrameReadSource field) (symbol::tail))) =
      some (capacityFrameCfg (some (.read field))
        (capacityFramePut (capacityFramePrepend (capacityFrameReadRest field) [symbol] words) (capacityFrameReadSource field) tail)) := by
  change some (TM2.stepAux (capacityFrameProgram (.read field)) capacityFrameInitial
    (capacityFrameTapes (capacityFramePut words (capacityFrameReadSource field) (symbol::tail)))) = _
  simp only [capacityFrameProgram,capacityFramePop,TM2.stepAux,capacityFrameTapeRead,capacityFrameGetPut,ite_true,capacityFrameTapeWrite,
    capacityFramePutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.some.injEq,body,decide_false,Bool.cond_false]
  rw [capacityFrameKeepStepAux,capacityFramePrependWrite _ (capacityFrameReadUnique field) _ (capacityFrameReadApart field)]
  rfl

private theorem capacityFrameReadLast (field : CapacityFrameField) (tail : List CapacityFrameSymbol) (words : CapacityFrameWords) :
    steinerUnaryWeightedCapacityFrameMachine.step (capacityFrameCfg (some (.read field))
      (capacityFramePut words (capacityFrameReadSource field) (capacityFrameReadEnd field::tail))) =
      some (capacityFrameCfg (some (capacityFrameReadNext field)) (capacityFramePut words (capacityFrameReadSource field) tail)) := by
  change some (TM2.stepAux (capacityFrameProgram (.read field)) capacityFrameInitial
    (capacityFrameTapes (capacityFramePut words (capacityFrameReadSource field) (capacityFrameReadEnd field::tail)))) = _
  simp only [capacityFrameProgram,capacityFramePop,TM2.stepAux,capacityFrameTapeRead,capacityFrameGetPut,ite_true,capacityFrameTapeWrite,
    capacityFramePutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,decide_true]
  rfl

private def capacityFrameScan (field : CapacityFrameField) (word tail : List CapacityFrameSymbol) (words : CapacityFrameWords)
    (body : ∀ s ∈ word, s ≠ capacityFrameReadEnd field) :
    CapacityFrameRun (capacityFrameCfg (some (.read field)) (capacityFramePut words (capacityFrameReadSource field)
        (word++capacityFrameReadEnd field::tail)))
      (capacityFrameCfg (some (capacityFrameReadNext field))
        (capacityFramePut (capacityFramePrepend (capacityFrameReadRest field) word.reverse words) (capacityFrameReadSource field) tail))
      (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,capacityFramePrependEmpty _ (capacityFrameReadUnique field)]
    exact capacityFrameOne (capacityFrameReadLast field tail words)
  | cons symbol word ih =>
    have first := capacityFrameOne (capacityFrameReadOne field symbol (word++capacityFrameReadEnd field::tail) words
      (body symbol List.mem_cons_self))
    have rest := ih (capacityFramePrepend (capacityFrameReadRest field) [symbol] words)
      (fun s present => body s (List.mem_cons_of_mem _ present))
    have run := capacityFrameThen first rest
    rw [capacityFramePrependAppend _ (capacityFrameReadUnique field)] at run
    simpa only [List.cons_append,List.reverse_cons,List.length_cons,Nat.add_comm] using run

private theorem capacityFrameInsertMark (word key : List CapacityFrameSymbol) :
    steinerUnaryWeightedCapacityFrameMachine.step (capacityFrameCfg (some .mark) {answer := word,originalKey := key}) =
      some (capacityFrameCfg (some (.move .feedOriginalKey)) {answer := capacityFrameMark::word,originalKey := key}) := by
  change some (TM2.stepAux (capacityFrameProgram .mark) capacityFrameInitial (capacityFrameTapes {answer := word,originalKey := key})) = _
  simp only [capacityFrameProgram,TM2.stepAux,capacityFrameTapeRead,capacityFrameGet,capacityFrameTapeWrite,capacityFramePut]
  rfl

private theorem capacityFrameMapSafe (word : List SteinerAlignmentSymbol) : ∀ s ∈ word.map steinerWeightedCapacityFrameSymbol, s ≠ capacityFrameMark := by
  intro s member equal
  obtain ⟨symbol,_,rfl⟩ := List.mem_map.mp member
  cases symbol with
  | inl word => cases equal
  | inr bits => obtain ⟨tag,bit⟩ := bits; cases tag <;> cases equal

private theorem capacityFrameAttachmentsSafe {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) :
    ∀ s ∈ encodeSteinerUnaryWeightedCapacityAttachments free ceiling, s ≠ capacityFrameMark := by
  rw [encodeSteinerUnaryWeightedCapacityAttachments,← capacityFrameKeys free]
  simp only [← List.map_cons,← List.map_singleton,← List.map_append]
  exact capacityFrameMapSafe _

private theorem capacityFrameKeySafe {n : ℕ} (arcs : List (Fin n × Fin n)) :
    ∀ s ∈ encodeSteinerUnaryCutRowStream arcs, s ≠ capacityFrameStateMark := by
  rw [← capacityFrameKeys arcs]
  intro s member
  obtain ⟨symbol,inside,rfl⟩ := List.mem_map.mp member
  obtain ⟨word,_,rfl⟩ := List.mem_map.mp inside
  intro equal
  cases equal

private theorem capacityFrameStateAnswer {n : ℕ} (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    (steinerUnaryWeightedCapacityStateAnswer supply row).map steinerWeightedCapacityFrameSymbol =
      encodeSteinerUnaryCutRowStream [row.arc]++capacityFrameStateMark::
        (steinerWeightedCapacityStateTail supply row.paid).map steinerWeightedCapacityFrameSymbol := by
  change (((encodeSteinerUnaryArcRows [steinerUnaryArcValues row.arc]).map Sum.inl)++Sum.inr (true,true)::
    steinerWeightedCapacityStateTail supply row.paid).map steinerWeightedCapacityFrameSymbol = _
  simp only [List.map_append,List.map_cons]
  exact congrArg (fun key => key++capacityFrameStateMark::(steinerWeightedCapacityStateTail supply row.paid).map steinerWeightedCapacityFrameSymbol)
    (capacityFrameKeys [row.arc])

private theorem capacityFramePassive (saved : List CapacityFrameSymbol) (i : Fin 11) (below : i.val < 6) :
    capacityFrameTapes {attachments := saved} i = [] := by
  have notSaved : i ≠ (7 : Fin 11) := by intro same; rw [same] at below; omega
  simp [capacityFrameTapes,notSaved]

private theorem capacityFrameMount (saved : List CapacityFrameSymbol) (port : Fin 6) (hostPort : CapacityFramePort)
    (same : capacityFrameSlots port = capacityFrameSlot hostPort) (word : List SteinerAlignmentSymbol)
    (cfg : CapacityFrameChild.Cfg) (label : CapacityFrameLabel)
    (atLabel : (capacityFrameTag.returningConfiguration (.read .key) cfg).l = some label)
    (atRegister : capacityFrameTag.writeRegister cfg.var = capacityFrameInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn capacityFrameSlots capacityFrameTag (.read .key) (capacityFrameTapes {attachments := saved}) cfg =
      capacityFrameCfg (some label) (capacityFramePut {attachments := saved} hostPort (word.map steinerWeightedCapacityFrameSymbol)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton capacityFrameSlots capacityFrameTag (.read .key) _
    (fun i => capacityFramePassive saved _ i.isLt) cfg port word label _ atLabel atRegister atTapes,same,capacityFrameTapeWrite]
  rfl

private noncomputable def capacityFrameRunChild (saved : List CapacityFrameSymbol)
    {input output : List SteinerAlignmentSymbol} {time : ℕ} (run : TM2OutputsInTime CapacityFrameChild input (some output) time) :
    CapacityFrameRun (capacityFrameCfg (some capacityFrameChildStart) {input := input.map steinerWeightedCapacityFrameSymbol,attachments := saved})
      (capacityFrameCfg (some (.read .key)) {reply := output.map steinerWeightedCapacityFrameSymbol,attachments := saved}) time := by
  have first := capacityFrameMount saved 0 .input rfl input (initList CapacityFrameChild input) capacityFrameChildStart rfl rfl (fun _ => rfl)
  have last := capacityFrameMount saved 1 .reply rfl output (haltList CapacityFrameChild output) (.read .key) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run capacityFrameSlots capacityFrameTag (.read .key)
    (capacityFrameTapes {attachments := saved}) (base := CapacityFrameChild.m) (host := capacityFrameProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted
private def capacityFramePrepare {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (word : List CapacityFrameSymbol) :
    let F := encodeSteinerUnaryWeightedCapacityAttachments free ceiling
    CapacityFrameRun (initList steinerUnaryWeightedCapacityFrameMachine (F++capacityFrameMark::word))
      (capacityFrameCfg (some capacityFrameChildStart) {input := word,attachments := F.reverse}) (F.length+1) := by
  dsimp only
  rw [capacityFrameInit]
  have scan := capacityFrameScan .attachments (encodeSteinerUnaryWeightedCapacityAttachments free ceiling) word {}
    (capacityFrameAttachmentsSafe free ceiling)
  simpa only [capacityFrameReadSource,capacityFrameReadRest,capacityFrameReadEnd,capacityFrameReadNext,capacityFramePut,
    capacityFramePrepend,capacityFrameGet,List.foldl_cons,List.foldl_nil,List.append_nil] using scan

private def capacityFrameRestore (free key paid : List CapacityFrameSymbol) (safe : ∀ s ∈ key, s ≠ capacityFrameStateMark) :
    CapacityFrameRun (capacityFrameCfg (some (.read .key)) {reply := key++capacityFrameStateMark::paid,attachments := free.reverse})
      (haltList steinerUnaryWeightedCapacityFrameMachine (key++capacityFrameMark::(key++(free++paid))))
      (3*key.length+2*paid.length+free.length+7) := by
  let K := key.reverse
  let F := free.reverse
  have read := capacityFrameScan .key key paid {attachments := F} safe
  have park := capacityFrameMove .parkTail paid {attachments := F,originalKey := K,queryKey := K}
  have restore := capacityFrameMove .restoreTail paid.reverse {attachments := F,originalKey := K,queryKey := K}
  have attachments := capacityFrameMove .feedAttachments F {answer := paid,originalKey := K,queryKey := K}
  have query := capacityFrameMove .feedQueryKey K {answer := free++paid,originalKey := K}
  have mark := capacityFrameOne (capacityFrameInsertMark (key++(free++paid)) K)
  have original := capacityFrameMove .feedOriginalKey K {answer := capacityFrameMark::(key++(free++paid))}
  simp only [capacityFrameReadSource,capacityFrameReadRest,capacityFrameReadEnd,capacityFrameReadNext,capacityFramePut,
    capacityFrameGet,capacityFramePrepend,List.foldl_cons,List.foldl_nil,List.append_nil] at read
  simp only [capacityFrameSource,capacityFrameDestination,capacityFrameAfter,capacityFramePut,capacityFrameGet,capacityFramePrepend,
    K,F,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park restore attachments query original
  have first := capacityFrameThen (capacityFrameThen (capacityFrameThen read park) restore) attachments
  have last := capacityFrameThen (capacityFrameThen query mark) original
  rw [capacityFrameHalt]
  exact capacityFrameWithin (capacityFrameThen first last) (by omega)

private theorem capacityFrameStateLengths {n : ℕ} (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    (encodeSteinerUnaryCutRowStream [row.arc]).length+
      ((steinerWeightedCapacityStateTail supply row.paid).map steinerWeightedCapacityFrameSymbol).length ≤
        (encodeSteinerUnaryWeightedCapacityState supply row).length+3 := by
  have fits := steinerUnaryWeightedCapacityStateAnswer_length_le supply row
  have shape := congrArg List.length (capacityFrameStateAnswer supply row)
  simp only [List.length_map,List.length_append,List.length_cons] at shape
  simp only [List.length_map]
  omega

/-- The complete capacity-row request fits in twice the input length plus five symbols. -/
theorem steinerUnaryWeightedCapacityFrameAnswer_length_le {n : ℕ} (free : List (Fin n × Fin n))
    (ceiling : List Bool) (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    (encodeSteinerUnaryWeightedCapacityRow free ceiling supply row).length ≤
      2*(encodeSteinerUnaryWeightedCapacityFrame free ceiling supply row).length+5 := by
  have fits := capacityFrameStateLengths supply row
  rw [encodeSteinerUnaryWeightedCapacityRow_components,encodeSteinerUnaryWeightedCapacityFrame]
  simp only [List.length_append,List.length_cons,List.length_map] at fits ⊢
  omega

/-- Reframe one current row as the exact existing weighted capacity request. -/
noncomputable def steinerUnaryWeightedCapacityFrameMachine_run {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    let input := encodeSteinerUnaryWeightedCapacityFrame free ceiling supply row
    TM2OutputsInTime steinerUnaryWeightedCapacityFrameMachine input
      (some (encodeSteinerUnaryWeightedCapacityRow free ceiling supply row)) (5*input.length+20) := by
  let F := encodeSteinerUnaryWeightedCapacityAttachments free ceiling
  let K := encodeSteinerUnaryCutRowStream [row.arc]
  let P := (steinerWeightedCapacityStateTail supply row.paid).map steinerWeightedCapacityFrameSymbol
  let I := encodeSteinerUnaryWeightedCapacityState supply row
  let X := (encodeSteinerUnaryWeightedCapacityFrame free ceiling supply row).length
  have size : X = F.length+I.length+1 := by
    change (F++capacityFrameMark::I.map steinerWeightedCapacityFrameSymbol).length = _
    simp only [List.length_append,List.length_cons,List.length_map]
    omega
  have first := capacityFramePrepare free ceiling (I.map steinerWeightedCapacityFrameSymbol)
  have child := capacityFrameRunChild F.reverse (steinerUnaryWeightedCapacityStateMachine_run supply row)
  have last := capacityFrameRestore F K P (capacityFrameKeySafe [row.arc])
  dsimp only at first
  rw [capacityFrameStateAnswer] at child
  have run := capacityFrameThen (capacityFrameThen first child) last
  have fits := capacityFrameStateLengths supply row
  dsimp only
  rw [encodeSteinerUnaryWeightedCapacityRow_components]
  apply capacityFrameWithin run
  change F.length+1+(2*I.length+8)+(3*K.length+2*P.length+F.length+7) ≤ 5*X+20
  change K.length+P.length ≤ I.length+3 at fits
  omega

/-- Restoring the ordered key and the two shared suffixes has a uniform native linear clock. -/
noncomputable def steinerUnaryWeightedCapacityFrameMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List (Fin n × Fin n) × List Bool × ℕ × BinaryWeightedPairRow (Fin n) =>
        encodeSteinerUnaryWeightedCapacityFrame request.2.1 request.2.2.1 request.2.2.2.1 request.2.2.2.2)
      id (fun request => encodeSteinerUnaryWeightedCapacityRow request.2.1 request.2.2.1 request.2.2.2.1 request.2.2.2.2) where
  tm := steinerUnaryWeightedCapacityFrameMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 5*Polynomial.X+Polynomial.C 20
  outputsFun request := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_add]
      using steinerUnaryWeightedCapacityFrameMachine_run request.2.1 request.2.2.1 request.2.2.2.1 request.2.2.2.2

end OnlineReachabilityPreservers
