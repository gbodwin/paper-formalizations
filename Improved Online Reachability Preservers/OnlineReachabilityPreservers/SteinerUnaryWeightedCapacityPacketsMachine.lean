import OnlineReachabilityPreservers.SteinerUnaryWeightedCapacityFrameMachine
import OnlineReachabilityPreservers.SteinerUnaryWeightedSeparatorMachine
import OnlineReachabilityPreservers.SteinerUnaryWeightedStateTableMachine

/-! Recover ordered capacity request packets from the current stored table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CapacityPacketsSymbol := SteinerWeightedCapacityTableSymbol
private def capacityPacketsMark : CapacityPacketsSymbol := Sum.inl ()
private def capacityPacketsWrap (word : List SteinerGraphSeedStartSymbol) : List CapacityPacketsSymbol := word.map Sum.inr
private def capacityPacketsStoredSymbol (symbol : SteinerAlignmentSymbol) : CapacityPacketsSymbol :=
  Sum.inr (steinerWeightedCapacityFrameSymbol symbol)
private def capacityPacketsRowMark : CapacityPacketsSymbol := capacityPacketsStoredSymbol (Sum.inr (true,true))
private def capacityPacketsState (word : List SteinerAlignmentSymbol) : List CapacityPacketsSymbol :=
  word.map capacityPacketsStoredSymbol

/-- The fixed data preceding each current stored row in a capacity query. -/
def encodeSteinerUnaryWeightedCapacityContext {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ) :
    List SteinerGraphSeedStartSymbol :=
  encodeSteinerUnaryWeightedCapacityAttachments free ceiling++Sum.inl ()::
    ((List.replicate supply (Sum.inl (some true))++[Sum.inr (true,true)]).map steinerWeightedCapacityFrameSymbol)

/-- Reusing the one fixed context yields the exact per-row native input. -/
theorem encodeSteinerUnaryWeightedCapacityFrame_stored {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    encodeSteinerUnaryWeightedCapacityFrame free ceiling supply row = encodeSteinerUnaryWeightedCapacityContext free ceiling supply++
      (encodeSteinerUnaryWeightedStateRow row).map steinerWeightedCapacityFrameSymbol := by
  let H := encodeSteinerUnaryWeightedCapacityAttachments free ceiling
  let C : List SteinerAlignmentSymbol := List.replicate supply (Sum.inl (some true))
  let M : SteinerAlignmentSymbol := Sum.inr (true,true)
  let S := encodeSteinerUnaryWeightedStateRow row
  let embed := steinerWeightedCapacityFrameSymbol
  change H++Sum.inl ()::((C++M::S).map embed) = (H++Sum.inl ()::((C++[M]).map embed))++S.map embed
  simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]

/-- Read the shared context once before the compact stored table. -/
def encodeSteinerUnaryWeightedCapacityPackets {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) : List SteinerWeightedCapacityTableSymbol :=
  capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply)++capacityPacketsMark::
    capacityPacketsState (encodeSteinerUnaryWeightedStateTable rows)

/-- Each output packet is precisely one request of the existing capacity table. -/
def steinerUnaryWeightedCapacityPacketsAnswer {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) : List SteinerWeightedCapacityTableSymbol :=
  rows.flatMap fun row => capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityRow free ceiling supply row)++[capacityPacketsMark]

/-- The separator input is its fixed empty-table prefix followed by these ordered packets. -/
theorem encodeSteinerUnaryWeightedSeparator_packets {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    encodeSteinerUnaryWeightedSeparator arcs free ceiling rows source target supply =
      encodeSteinerUnaryWeightedSeparator arcs free ceiling [] source target supply++
        steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows := by
  have table : encodeSteinerUnaryWeightedCapacityTable free ceiling supply rows =
      encodeSteinerUnaryWeightedCapacityTable free ceiling supply []++steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows := by
    let H := capacityPacketsWrap (encodeSteinerUnaryResidualGraph (n := n) [])
    let P := steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows
    change H++capacityPacketsMark::P = (H++[capacityPacketsMark])++P
    simp only [List.append_assoc,List.singleton_append]
  unfold encodeSteinerUnaryWeightedSeparator
  rw [table]
  simp only [List.append_assoc,List.cons_append]

private abbrev CapacityPacketsChild := steinerUnaryWeightedCapacityFrameMachine
private instance : Fintype CapacityPacketsChild.Λ := CapacityPacketsChild.ΛFin
private instance : Fintype CapacityPacketsChild.σ := CapacityPacketsChild.σFin

private inductive CapacityPacketsField where
  | context | row
  deriving DecidableEq

private instance : Fintype CapacityPacketsField where
  elems := {.context,.row}
  complete := by intro field; cases field <;> simp

private inductive CapacityPacketsMove where
  | sendRow | copyContext | restoreContext | collect | finish | clearContext
  deriving DecidableEq

private instance : Fintype CapacityPacketsMove where
  elems := {.sendRow,.copyContext,.restoreContext,.collect,.finish,.clearContext}
  complete := by intro part; cases part <;> simp

private inductive CapacityPacketsLabel where
  | read (field : CapacityPacketsField) | move (part : CapacityPacketsMove) | seal
  | child (label : CapacityPacketsChild.Λ)
  deriving Fintype

private inductive CapacityPacketsPort where
  | request | reply | input | answer | context | replay | row | archive
  deriving DecidableEq

private def capacityPacketsSlot : CapacityPacketsPort → Fin 17
  | .request => 0
  | .reply => 6
  | .input => 11
  | .answer => 12
  | .context => 13
  | .replay => 14
  | .row => 15
  | .archive => 16

private abbrev CapacityPacketsRegister := Option CapacityPacketsSymbol × CapacityPacketsChild.σ
private abbrev CapacityPacketsCode := StackMachineTag.Program (Fin 17) CapacityPacketsSymbol CapacityPacketsLabel CapacityPacketsRegister

private def capacityPacketsInitial : CapacityPacketsRegister := (none,CapacityPacketsChild.initialState)
private def capacityPacketsNext (label : CapacityPacketsLabel) : CapacityPacketsCode :=
  load (fun _ => capacityPacketsInitial) (goto fun _ => label)
private def capacityPacketsStop : CapacityPacketsCode := load (fun _ => capacityPacketsInitial) halt
private def capacityPacketsPop (port : CapacityPacketsPort) (rest : CapacityPacketsCode) : CapacityPacketsCode :=
  pop (capacityPacketsSlot port) (fun _ s => (s,CapacityPacketsChild.initialState)) rest
private def capacityPacketsKeep (ports : List CapacityPacketsPort) (rest : CapacityPacketsCode) : CapacityPacketsCode :=
  ports.foldr (fun port code => push (capacityPacketsSlot port) (fun r => r.1.getD capacityPacketsMark) code) rest

private def capacityPacketsChildStart : CapacityPacketsLabel := .child CapacityPacketsChild.main

private def capacityPacketsReadMark : CapacityPacketsField → CapacityPacketsSymbol
  | .context => capacityPacketsMark
  | .row => capacityPacketsRowMark

private def capacityPacketsReadRest : CapacityPacketsField → List CapacityPacketsPort
  | .context => [.context]
  | .row => [.row]

private def capacityPacketsReadNext : CapacityPacketsField → CapacityPacketsLabel
  | .context => .read .row
  | .row => .move .sendRow

private def capacityPacketsSource : CapacityPacketsMove → CapacityPacketsPort
  | .sendRow => .row
  | .copyContext | .clearContext => .context
  | .restoreContext => .replay
  | .collect => .reply
  | .finish => .archive

private def capacityPacketsDestination : CapacityPacketsMove → List CapacityPacketsPort
  | .sendRow => [.request]
  | .copyContext => [.request,.replay]
  | .restoreContext => [.context]
  | .collect => [.archive]
  | .finish => [.answer]
  | .clearContext => []

private def capacityPacketsAfter : CapacityPacketsMove → Option CapacityPacketsLabel
  | .sendRow => some (.move .copyContext)
  | .copyContext => some (.move .restoreContext)
  | .restoreContext => some capacityPacketsChildStart
  | .collect => some .seal
  | .finish => some (.move .clearContext)
  | .clearContext => none

private def capacityPacketsTag :
    StackMachineTag SteinerGraphSeedStartSymbol CapacityPacketsSymbol CapacityPacketsChild.Λ CapacityPacketsLabel CapacityPacketsChild.σ
      CapacityPacketsRegister where
  writeSymbol := Sum.inr
  readSymbol
    | .inl () => none
    | .inr symbol => some symbol
  writeRegister r := (none,r)
  readRegister r := r.2
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def capacityPacketsSlots : Fin 11 ↪ Fin 17 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 17 → ℕ) same)

private def capacityPacketsProgram : CapacityPacketsLabel → CapacityPacketsCode
  | .read field => capacityPacketsPop .input <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some (capacityPacketsReadMark field)))
          (capacityPacketsNext (capacityPacketsReadNext field))
          (capacityPacketsKeep (capacityPacketsReadRest field) (capacityPacketsNext (.read field))))
        (if field = .row then capacityPacketsNext (.move .finish) else capacityPacketsStop)
  | .move part => capacityPacketsPop (capacityPacketsSource part) <|
      branch (fun r => r.1.isSome) (capacityPacketsKeep (capacityPacketsDestination part) (capacityPacketsNext (.move part)))
        ((capacityPacketsAfter part).elim capacityPacketsStop capacityPacketsNext)
  | .seal => push (capacityPacketsSlot .archive) (fun _ => capacityPacketsMark) (capacityPacketsNext (.read .row))
  | .child label => StackIndexEmbedding.statement capacityPacketsSlots
      (capacityPacketsTag.returningStatement (.move .collect) (CapacityPacketsChild.m label))

/-- Reuse the fixed query context while restoring every capacity request from the stored table. -/
abbrev steinerUnaryWeightedCapacityPacketsMachine : FinTM2 where
  K := Fin 17
  k₀ := 11
  k₁ := 12
  Γ _ := CapacityPacketsSymbol
  Λ := CapacityPacketsLabel
  main := .read .context
  σ := CapacityPacketsRegister
  initialState := capacityPacketsInitial
  m := capacityPacketsProgram

@[ext]
private structure CapacityPacketsWords where
  request : List CapacityPacketsSymbol := []
  reply : List CapacityPacketsSymbol := []
  input : List CapacityPacketsSymbol := []
  answer : List CapacityPacketsSymbol := []
  context : List CapacityPacketsSymbol := []
  replay : List CapacityPacketsSymbol := []
  row : List CapacityPacketsSymbol := []
  archive : List CapacityPacketsSymbol := []

private def capacityPacketsGet (words : CapacityPacketsWords) : CapacityPacketsPort → List CapacityPacketsSymbol
  | .request => words.request
  | .reply => words.reply
  | .input => words.input
  | .answer => words.answer
  | .context => words.context
  | .replay => words.replay
  | .row => words.row
  | .archive => words.archive

private def capacityPacketsPut (words : CapacityPacketsWords) (port : CapacityPacketsPort) (data : List CapacityPacketsSymbol) : CapacityPacketsWords :=
  match port with
  | .request => {words with request := data}
  | .reply => {words with reply := data}
  | .input => {words with input := data}
  | .answer => {words with answer := data}
  | .context => {words with context := data}
  | .replay => {words with replay := data}
  | .row => {words with row := data}
  | .archive => {words with archive := data}

private def capacityPacketsTapes (words : CapacityPacketsWords) (i : Fin 17) : List CapacityPacketsSymbol :=
  if i = 0 then words.request else if i = 6 then words.reply else if i = 11 then words.input else
  if i = 12 then words.answer else if i = 13 then words.context else if i = 14 then words.replay else
  if i = 15 then words.row else if i = 16 then words.archive else []

private def capacityPacketsCfg (label : Option CapacityPacketsLabel) (words : CapacityPacketsWords) : steinerUnaryWeightedCapacityPacketsMachine.Cfg :=
  ⟨label,capacityPacketsInitial,capacityPacketsTapes words⟩
private abbrev CapacityPacketsRun (a b : steinerUnaryWeightedCapacityPacketsMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedCapacityPacketsMachine.step a (some b) time

private def capacityPacketsOne {a b : steinerUnaryWeightedCapacityPacketsMachine.Cfg}
    (step : steinerUnaryWeightedCapacityPacketsMachine.step a = some b) : CapacityPacketsRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def capacityPacketsThen {a b c : steinerUnaryWeightedCapacityPacketsMachine.Cfg} {x y : ℕ}
    (first : CapacityPacketsRun a b x) (second : CapacityPacketsRun b c y) : CapacityPacketsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def capacityPacketsWithin {a b : steinerUnaryWeightedCapacityPacketsMachine.Cfg} {x y : ℕ}
    (run : CapacityPacketsRun a b x) (fits : x ≤ y) : CapacityPacketsRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem capacityPacketsTapeRead (words : CapacityPacketsWords) (port : CapacityPacketsPort) :
    capacityPacketsTapes words (capacityPacketsSlot port) = capacityPacketsGet words port := by
  cases port <;> rfl

private theorem capacityPacketsTapeWrite (words : CapacityPacketsWords) (port : CapacityPacketsPort) (data : List CapacityPacketsSymbol) :
    Function.update (capacityPacketsTapes words) (capacityPacketsSlot port) data =
      capacityPacketsTapes (capacityPacketsPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem capacityPacketsGetPut (words : CapacityPacketsWords) (port read : CapacityPacketsPort) (data : List CapacityPacketsSymbol) :
    capacityPacketsGet (capacityPacketsPut words port data) read = if read = port then data else capacityPacketsGet words read := by
  cases port <;> cases read <;> rfl

private theorem capacityPacketsPutPut (words : CapacityPacketsWords) (port : CapacityPacketsPort)
    (first second : List CapacityPacketsSymbol) :
    capacityPacketsPut (capacityPacketsPut words port first) port second = capacityPacketsPut words port second := by
  cases port <;> rfl

private theorem capacityPacketsWordsEq {a b : CapacityPacketsWords} (equal : ∀ port, capacityPacketsGet a port = capacityPacketsGet b port) :
    a = b :=
  CapacityPacketsWords.ext
    (equal .request) (equal .reply) (equal .input) (equal .answer) (equal .context) (equal .replay) (equal .row) (equal .archive)

private def capacityPacketsPrepend (ports : List CapacityPacketsPort) (data : List CapacityPacketsSymbol)
    (words : CapacityPacketsWords) : CapacityPacketsWords :=
  ports.foldl (fun ws port => capacityPacketsPut ws port (data++capacityPacketsGet ws port)) words

private theorem capacityPacketsPrependRead (ports : List CapacityPacketsPort) (unique : ports.Nodup)
    (data : List CapacityPacketsSymbol) (words : CapacityPacketsWords) (port : CapacityPacketsPort) :
    capacityPacketsGet (capacityPacketsPrepend ports data words) port =
      if port ∈ ports then data++capacityPacketsGet words port else capacityPacketsGet words port := by
  induction ports generalizing words with
  | nil => simp [capacityPacketsPrepend]
  | cons first rest ih =>
    let next := capacityPacketsPut words first (data++capacityPacketsGet words first)
    have separate := List.nodup_cons.mp unique
    change capacityPacketsGet (capacityPacketsPrepend rest data next) port =
      if port ∈ first::rest then data++capacityPacketsGet words port else capacityPacketsGet words port
    rw [ih separate.2,capacityPacketsGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem capacityPacketsPrependEmpty (ports : List CapacityPacketsPort) (unique : ports.Nodup) (words : CapacityPacketsWords) :
    capacityPacketsPrepend ports [] words = words := by
  apply capacityPacketsWordsEq
  intro port
  simp only [capacityPacketsPrependRead ports unique,List.nil_append,ite_self]

private theorem capacityPacketsPrependAppend (ports : List CapacityPacketsPort) (unique : ports.Nodup)
    (first second : List CapacityPacketsSymbol) (words : CapacityPacketsWords) :
    capacityPacketsPrepend ports first (capacityPacketsPrepend ports second words) = capacityPacketsPrepend ports (first++second) words := by
  apply capacityPacketsWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [capacityPacketsPrependRead ports unique,present,List.append_assoc]

private theorem capacityPacketsPrependWrite (ports : List CapacityPacketsPort) (unique : ports.Nodup)
    (part : CapacityPacketsPort) (apart : part ∉ ports) (prefixWord data : List CapacityPacketsSymbol) (words : CapacityPacketsWords) :
    capacityPacketsPrepend ports prefixWord (capacityPacketsPut words part data) =
      capacityPacketsPut (capacityPacketsPrepend ports prefixWord words) part data := by
  apply capacityPacketsWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [capacityPacketsPrependRead ports unique,capacityPacketsGetPut,apart]
  · simp [capacityPacketsPrependRead ports unique,capacityPacketsGetPut,same]

private theorem capacityPacketsKeepStepAux (ports : List CapacityPacketsPort) (symbol : CapacityPacketsSymbol)
    (rest : CapacityPacketsCode) (words : CapacityPacketsWords) :
    TM2.stepAux (capacityPacketsKeep ports rest)
        (some symbol,CapacityPacketsChild.initialState)
        (capacityPacketsTapes words) =
      TM2.stepAux rest
        (some symbol,CapacityPacketsChild.initialState)
        (capacityPacketsTapes (capacityPacketsPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (capacityPacketsKeep ports rest) _ (Function.update (capacityPacketsTapes words) (capacityPacketsSlot port)
        (symbol::capacityPacketsTapes words (capacityPacketsSlot port))) = _
    rw [capacityPacketsTapeRead,capacityPacketsTapeWrite]
    exact ih _

private theorem capacityPacketsMoveUnique (part : CapacityPacketsMove) : (capacityPacketsDestination part).Nodup := by
  cases part <;> decide +revert

private theorem capacityPacketsMoveApart (part : CapacityPacketsMove) : capacityPacketsSource part ∉ capacityPacketsDestination part := by
  cases part <;> decide +revert

private theorem capacityPacketsMoveOne (part : CapacityPacketsMove) (symbol : CapacityPacketsSymbol) (tail : List CapacityPacketsSymbol)
    (words : CapacityPacketsWords) :
    steinerUnaryWeightedCapacityPacketsMachine.step
      (capacityPacketsCfg (some (.move part)) (capacityPacketsPut words (capacityPacketsSource part) (symbol::tail))) =
      some (capacityPacketsCfg (some (.move part))
        (capacityPacketsPut (capacityPacketsPrepend (capacityPacketsDestination part) [symbol] words) (capacityPacketsSource part) tail)) := by
  change some (TM2.stepAux (capacityPacketsProgram (.move part)) capacityPacketsInitial
    (capacityPacketsTapes (capacityPacketsPut words (capacityPacketsSource part) (symbol::tail)))) = _
  simp only [capacityPacketsProgram,capacityPacketsPop,TM2.stepAux,capacityPacketsTapeRead,capacityPacketsGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,capacityPacketsTapeWrite,capacityPacketsPutPut]
  rw [capacityPacketsKeepStepAux,capacityPacketsPrependWrite _ (capacityPacketsMoveUnique part) _ (capacityPacketsMoveApart part)]
  rfl

private theorem capacityPacketsMoveLast (part : CapacityPacketsMove) (words : CapacityPacketsWords) :
    steinerUnaryWeightedCapacityPacketsMachine.step
      (capacityPacketsCfg (some (.move part)) (capacityPacketsPut words (capacityPacketsSource part) [])) =
      some (capacityPacketsCfg (capacityPacketsAfter part) (capacityPacketsPut words (capacityPacketsSource part) [])) := by
  change some (TM2.stepAux (capacityPacketsProgram (.move part)) capacityPacketsInitial
    (capacityPacketsTapes (capacityPacketsPut words (capacityPacketsSource part) []))) = _
  simp only [capacityPacketsProgram,capacityPacketsPop,TM2.stepAux,capacityPacketsTapeRead,capacityPacketsGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,capacityPacketsTapeWrite,capacityPacketsPutPut]
  cases capacityPacketsAfter part <;> rfl

private def capacityPacketsMove (part : CapacityPacketsMove) (word : List CapacityPacketsSymbol) (words : CapacityPacketsWords) :
    CapacityPacketsRun (capacityPacketsCfg (some (.move part)) (capacityPacketsPut words (capacityPacketsSource part) word))
      (capacityPacketsCfg (capacityPacketsAfter part) (capacityPacketsPut
        (capacityPacketsPrepend (capacityPacketsDestination part) word.reverse words) (capacityPacketsSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,capacityPacketsPrependEmpty _ (capacityPacketsMoveUnique part)]
    exact capacityPacketsOne (capacityPacketsMoveLast part words)
  | cons symbol word ih =>
    have first := capacityPacketsOne (capacityPacketsMoveOne part symbol word words)
    have all := capacityPacketsThen first (ih (capacityPacketsPrepend (capacityPacketsDestination part) [symbol] words))
    rw [capacityPacketsPrependAppend _ (capacityPacketsMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem capacityPacketsInit (word : List CapacityPacketsSymbol) :
    initList steinerUnaryWeightedCapacityPacketsMachine word = capacityPacketsCfg (some (.read .context)) {input := word} := by
  apply congrArg (fun stk : Fin 17 → List CapacityPacketsSymbol =>
    (⟨some (.read .context),capacityPacketsInitial,stk⟩ : steinerUnaryWeightedCapacityPacketsMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem capacityPacketsHalt (word : List CapacityPacketsSymbol) :
    haltList steinerUnaryWeightedCapacityPacketsMachine word = capacityPacketsCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 17 → List CapacityPacketsSymbol =>
    (⟨none,capacityPacketsInitial,stk⟩ : steinerUnaryWeightedCapacityPacketsMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem capacityPacketsReadUnique (field : CapacityPacketsField) : (capacityPacketsReadRest field).Nodup := by
  cases field <;> decide +revert

private theorem capacityPacketsReadApart (field : CapacityPacketsField) : .input ∉ capacityPacketsReadRest field := by
  cases field <;> decide +revert

private theorem capacityPacketsReadOne (field : CapacityPacketsField) (symbol : CapacityPacketsSymbol) (tail : List CapacityPacketsSymbol)
    (words : CapacityPacketsWords) (body : symbol ≠ capacityPacketsReadMark field) :
    steinerUnaryWeightedCapacityPacketsMachine.step (capacityPacketsCfg (some (.read field))
        (capacityPacketsPut words (.input) (symbol::tail))) =
      some (capacityPacketsCfg (some (.read field))
        (capacityPacketsPut (capacityPacketsPrepend (capacityPacketsReadRest field) [symbol] words) (.input) tail)) := by
  change some (TM2.stepAux (capacityPacketsProgram (.read field)) capacityPacketsInitial
    (capacityPacketsTapes (capacityPacketsPut words (.input) (symbol::tail)))) = _
  simp only [capacityPacketsProgram,capacityPacketsPop,TM2.stepAux,capacityPacketsTapeRead,capacityPacketsGetPut,ite_true,capacityPacketsTapeWrite,
    capacityPacketsPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.some.injEq,body,decide_false,Bool.cond_false]
  rw [capacityPacketsKeepStepAux,capacityPacketsPrependWrite _ (capacityPacketsReadUnique field) _ (capacityPacketsReadApart field)]
  rfl

private theorem capacityPacketsReadLast (field : CapacityPacketsField) (tail : List CapacityPacketsSymbol) (words : CapacityPacketsWords) :
    steinerUnaryWeightedCapacityPacketsMachine.step (capacityPacketsCfg (some (.read field))
      (capacityPacketsPut words (.input) (capacityPacketsReadMark field::tail))) =
      some (capacityPacketsCfg (some (capacityPacketsReadNext field)) (capacityPacketsPut words (.input) tail)) := by
  change some (TM2.stepAux (capacityPacketsProgram (.read field)) capacityPacketsInitial
    (capacityPacketsTapes (capacityPacketsPut words (.input) (capacityPacketsReadMark field::tail)))) = _
  simp only [capacityPacketsProgram,capacityPacketsPop,TM2.stepAux,capacityPacketsTapeRead,capacityPacketsGetPut,ite_true,capacityPacketsTapeWrite,
    capacityPacketsPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,decide_true]
  rfl

private def capacityPacketsScan (field : CapacityPacketsField) (word tail : List CapacityPacketsSymbol) (words : CapacityPacketsWords)
    (body : ∀ s ∈ word, s ≠ capacityPacketsReadMark field) :
    CapacityPacketsRun (capacityPacketsCfg (some (.read field)) (capacityPacketsPut words (.input)
        (word++capacityPacketsReadMark field::tail)))
      (capacityPacketsCfg (some (capacityPacketsReadNext field))
        (capacityPacketsPut (capacityPacketsPrepend (capacityPacketsReadRest field) word.reverse words) (.input) tail))
      (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,capacityPacketsPrependEmpty _ (capacityPacketsReadUnique field)]
    exact capacityPacketsOne (capacityPacketsReadLast field tail words)
  | cons symbol word ih =>
    have first := capacityPacketsOne (capacityPacketsReadOne field symbol (word++capacityPacketsReadMark field::tail) words
      (body symbol List.mem_cons_self))
    have rest := ih (capacityPacketsPrepend (capacityPacketsReadRest field) [symbol] words)
      (fun s present => body s (List.mem_cons_of_mem _ present))
    have run := capacityPacketsThen first rest
    rw [capacityPacketsPrependAppend _ (capacityPacketsReadUnique field)] at run
    simpa only [List.cons_append,List.reverse_cons,List.length_cons,Nat.add_comm] using run

private theorem capacityPacketsSeal (words : CapacityPacketsWords) :
    steinerUnaryWeightedCapacityPacketsMachine.step (capacityPacketsCfg (some .seal) words) =
      some (capacityPacketsCfg (some (.read .row)) {words with archive := capacityPacketsMark::words.archive}) := by
  change some (TM2.stepAux (capacityPacketsProgram .seal) capacityPacketsInitial (capacityPacketsTapes words)) = _
  simp only [capacityPacketsProgram,TM2.stepAux,capacityPacketsTapeRead,capacityPacketsGet,capacityPacketsTapeWrite,capacityPacketsPut]
  rfl

private theorem capacityPacketsEndRows (context archive : List CapacityPacketsSymbol) :
    steinerUnaryWeightedCapacityPacketsMachine.step (capacityPacketsCfg (some (.read .row)) {context := context,archive := archive}) =
      some (capacityPacketsCfg (some (.move .finish)) {context := context,archive := archive}) := by
  change some (TM2.stepAux (capacityPacketsProgram (.read .row)) capacityPacketsInitial
    (capacityPacketsTapes {context := context,archive := archive})) = _
  simp only [capacityPacketsProgram,capacityPacketsPop,TM2.stepAux,capacityPacketsTapeRead,capacityPacketsGet,capacityPacketsTapeWrite,
    capacityPacketsPut,List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,ite_true]
  rfl

private theorem capacityPacketsContextSafe (word : List SteinerGraphSeedStartSymbol) :
    ∀ s ∈ capacityPacketsWrap word, s ≠ capacityPacketsMark := by
  intro s member equal
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp member
  cases equal

private theorem capacityPacketsRawRowSafe {n : ℕ} (row : BinaryWeightedPairRow (Fin n)) :
    (Sum.inr (true,true) : SteinerAlignmentSymbol) ∉ encodeSteinerUnaryWeightedStateRow row := by
  let key : List SteinerAlignmentSymbol := (encodeSteinerUnaryArcRows [steinerUnaryArcValues row.arc]).map Sum.inl
  have keyOK : (Sum.inr (true,true) : SteinerAlignmentSymbol) ∉ key := by simp [key]
  cases paid : row.paid with
  | none =>
    have shape : encodeSteinerUnaryWeightedStateRow row = key++[Sum.inr (false,true)] := by
      simp only [encodeSteinerUnaryWeightedStateRow,paid]
      rfl
    rw [shape]
    simp [keyOK]
  | some entry =>
    obtain ⟨cost,state⟩ := entry
    have shape : encodeSteinerUnaryWeightedStateRow row = key++Sum.inr (true,false)::encodeSteinerBinaryWeightedCharge cost state := by
      simp only [encodeSteinerUnaryWeightedStateRow,paid]
      rfl
    rw [shape]
    simp [keyOK,encodeSteinerBinaryWeightedCharge,encodeSteinerAlignmentWord]
    intro same
    cases same

private theorem capacityPacketsRowSafe {n : ℕ} (row : BinaryWeightedPairRow (Fin n)) :
    ∀ s ∈ capacityPacketsState (encodeSteinerUnaryWeightedStateRow row), s ≠ capacityPacketsRowMark := by
  intro s present equal
  obtain ⟨raw,member,rfl⟩ := List.mem_map.mp present
  have embedded := Sum.inr.inj equal
  have exact := congrArg steinerWeightedCapacityFrameAlignment embedded
  change steinerWeightedCapacityFrameAlignment (steinerWeightedCapacityFrameSymbol raw) =
    steinerWeightedCapacityFrameAlignment (steinerWeightedCapacityFrameSymbol (Sum.inr (true,true))) at exact
  have same := Option.some.inj (by simpa only [steinerWeightedCapacityFrameAlignment_symbol] using exact)
  exact capacityPacketsRawRowSafe row (same ▸ member)

private theorem capacityPacketsPassive (rest context archive : List CapacityPacketsSymbol) (i : Fin 17) (below : i.val < 11) :
    capacityPacketsTapes {input := rest,context := context,archive := archive} i = [] := by
  have notInput : i ≠ (11 : Fin 17) := by intro same; rw [same] at below; omega
  have notContext : i ≠ (13 : Fin 17) := by intro same; rw [same] at below; omega
  have notArchive : i ≠ (16 : Fin 17) := by intro same; rw [same] at below; omega
  simp [capacityPacketsTapes,notInput,notContext,notArchive]

private theorem capacityPacketsMount (rest context archive : List CapacityPacketsSymbol) (port : Fin 11) (hostPort : CapacityPacketsPort)
    (same : capacityPacketsSlots port = capacityPacketsSlot hostPort) (word : List SteinerGraphSeedStartSymbol) (cfg : CapacityPacketsChild.Cfg)
    (label : CapacityPacketsLabel) (atLabel : (capacityPacketsTag.returningConfiguration (.move .collect) cfg).l = some label)
    (atRegister : capacityPacketsTag.writeRegister cfg.var = capacityPacketsInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn capacityPacketsSlots capacityPacketsTag (.move .collect)
      (capacityPacketsTapes {input := rest,context := context,archive := archive}) cfg =
      capacityPacketsCfg (some label) (capacityPacketsPut {input := rest,context := context,archive := archive} hostPort
        (capacityPacketsWrap word)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton capacityPacketsSlots capacityPacketsTag (.move .collect) _
    (fun i => capacityPacketsPassive rest context archive _ i.isLt) cfg port word label _ atLabel atRegister atTapes,
    same,capacityPacketsTapeWrite]
  rfl

private noncomputable def capacityPacketsRunChild (rest context archive : List CapacityPacketsSymbol)
    {input output : List SteinerGraphSeedStartSymbol} {time : ℕ}
    (run : TM2OutputsInTime CapacityPacketsChild input (some output) time) :
    CapacityPacketsRun (capacityPacketsCfg (some capacityPacketsChildStart)
        {request := capacityPacketsWrap input,input := rest,context := context,archive := archive})
      (capacityPacketsCfg (some (.move .collect))
        {reply := capacityPacketsWrap output,input := rest,context := context,archive := archive}) time := by
  have first := capacityPacketsMount rest context archive 0 .request rfl input (initList CapacityPacketsChild input)
    capacityPacketsChildStart rfl rfl (fun _ => rfl)
  have last := capacityPacketsMount rest context archive 6 .reply rfl output (haltList CapacityPacketsChild output)
    (.move .collect) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run capacityPacketsSlots capacityPacketsTag (.move .collect)
    (capacityPacketsTapes {input := rest,context := context,archive := archive})
    (base := CapacityPacketsChild.m) (host := capacityPacketsProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted
private theorem capacityPacketsStoredCons {n : ℕ} (row : BinaryWeightedPairRow (Fin n)) (rows : List (BinaryWeightedPairRow (Fin n))) :
    capacityPacketsState (encodeSteinerUnaryWeightedStateTable (row::rows)) =
      capacityPacketsState (encodeSteinerUnaryWeightedStateRow row)++capacityPacketsRowMark::
        capacityPacketsState (encodeSteinerUnaryWeightedStateTable rows) := by
  simp only [encodeSteinerUnaryWeightedStateTable,List.flatMap_cons,capacityPacketsState,List.map_append,List.map_cons,
    List.append_assoc,List.singleton_append]
  rfl

private theorem capacityPacketsFrame {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityFrame free ceiling supply row) =
      capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply)++
        capacityPacketsState (encodeSteinerUnaryWeightedStateRow row) := by
  rw [encodeSteinerUnaryWeightedCapacityFrame_stored]
  simp only [capacityPacketsWrap,capacityPacketsState,List.map_append,List.map_map]
  rfl

private def capacityPacketsPrepare {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ)
    (rows : List (BinaryWeightedPairRow (Fin n))) :
    let C := capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply)
    let R := capacityPacketsState (encodeSteinerUnaryWeightedStateTable rows)
    CapacityPacketsRun (initList steinerUnaryWeightedCapacityPacketsMachine (encodeSteinerUnaryWeightedCapacityPackets free ceiling supply rows))
      (capacityPacketsCfg (some (.read .row)) {input := R,context := C.reverse}) (C.length+1) := by
  dsimp only [encodeSteinerUnaryWeightedCapacityPackets]
  rw [capacityPacketsInit]
  have scan := capacityPacketsScan .context (capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply))
    (capacityPacketsState (encodeSteinerUnaryWeightedStateTable rows)) {} (capacityPacketsContextSafe _)
  simpa only [capacityPacketsReadRest,capacityPacketsReadMark,capacityPacketsReadNext,capacityPacketsPut,capacityPacketsGet,
    capacityPacketsPrepend,List.foldl_cons,List.foldl_nil,List.append_nil] using scan

private def capacityPacketsStageRow (context row rest archive : List CapacityPacketsSymbol)
    (safe : ∀ s ∈ row, s ≠ capacityPacketsRowMark) :
    CapacityPacketsRun (capacityPacketsCfg (some (.read .row)) {
        input := row++capacityPacketsRowMark::rest
        context := context.reverse
        archive := archive })
      (capacityPacketsCfg (some capacityPacketsChildStart) {
        input := rest
        context := context.reverse
        archive := archive
        request := context++row }) (2*row.length+2*context.length+4) := by
  have scan := capacityPacketsScan .row row rest {context := context.reverse,archive := archive} safe
  have send := capacityPacketsMove .sendRow row.reverse {input := rest,context := context.reverse,archive := archive}
  have copy := capacityPacketsMove .copyContext context.reverse {input := rest,request := row,archive := archive}
  have putBack := capacityPacketsMove .restoreContext context {input := rest,request := context++row,archive := archive}
  simp only [capacityPacketsReadRest,capacityPacketsReadNext,capacityPacketsReadMark,capacityPacketsPut,capacityPacketsGet,
    capacityPacketsPrepend,List.foldl_cons,List.foldl_nil,List.append_nil] at scan
  simp only [capacityPacketsSource,capacityPacketsAfter,capacityPacketsDestination,capacityPacketsPut,capacityPacketsGet,capacityPacketsPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.length_reverse,List.reverse_reverse] at send copy putBack
  exact capacityPacketsWithin (capacityPacketsThen (capacityPacketsThen (capacityPacketsThen scan send) copy) putBack) (by omega)

private def capacityPacketsRecord (word rest context archive : List CapacityPacketsSymbol) :
    CapacityPacketsRun (capacityPacketsCfg (some (.move .collect)) {reply := word,input := rest,context := context,archive := archive})
      (capacityPacketsCfg (some (.read .row)) {input := rest,context := context,archive := (word++[capacityPacketsMark]).reverse++archive})
      (word.length+2) := by
  have collect := capacityPacketsMove .collect word {input := rest,context := context,archive := archive}
  have mark := capacityPacketsOne (capacityPacketsSeal {input := rest,context := context,archive := word.reverse++archive})
  simp only [capacityPacketsSource,capacityPacketsAfter,capacityPacketsDestination,capacityPacketsPut,capacityPacketsGet,capacityPacketsPrepend,
    List.foldl_cons,List.foldl_nil] at collect
  have run := capacityPacketsThen collect mark
  simp only [List.reverse_append,List.reverse_singleton,List.cons_append]
  exact capacityPacketsWithin run (by omega)

private noncomputable def capacityPacketsRunRow {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ)
    (row : BinaryWeightedPairRow (Fin n)) (rest archive : List CapacityPacketsSymbol) (X : ℕ)
    (fits : (encodeSteinerUnaryWeightedCapacityFrame free ceiling supply row).length ≤ X) :
    let C := capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply)
    let R := capacityPacketsState (encodeSteinerUnaryWeightedStateRow row)
    let O := capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityRow free ceiling supply row)
    CapacityPacketsRun (capacityPacketsCfg (some (.read .row)) {
        input := R++capacityPacketsRowMark::rest
        context := C.reverse
        archive := archive })
      (capacityPacketsCfg (some (.read .row)) {input := rest,context := C.reverse,archive := (O++[capacityPacketsMark]).reverse++archive})
      (9*X+31) := by
  let C := capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply)
  let R := capacityPacketsState (encodeSteinerUnaryWeightedStateRow row)
  let O := capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityRow free ceiling supply row)
  let I := encodeSteinerUnaryWeightedCapacityFrame free ceiling supply row
  have shape : capacityPacketsWrap I = C++R := capacityPacketsFrame free ceiling supply row
  have childLength : I.length = C.length+R.length := by
    have lengths := congrArg List.length shape
    simpa only [capacityPacketsWrap,List.length_map,List.length_append] using lengths
  have output : O.length ≤ 2*I.length+5 := by
    simpa only [O,capacityPacketsWrap,List.length_map] using steinerUnaryWeightedCapacityFrameAnswer_length_le free ceiling supply row
  have start := capacityPacketsStageRow C R rest archive (capacityPacketsRowSafe row)
  have child := capacityPacketsRunChild rest C.reverse archive (steinerUnaryWeightedCapacityFrameMachine_run free ceiling supply row)
  rw [shape] at child
  have record := capacityPacketsRecord O rest C.reverse archive
  have run := capacityPacketsThen (capacityPacketsThen start child) record
  dsimp only
  apply capacityPacketsWithin run
  change 2*R.length+2*C.length+4+(5*I.length+20)+(O.length+2) ≤ 9*X+31
  change I.length ≤ X at fits
  omega

private def capacityPacketsFinish (context word : List CapacityPacketsSymbol) :
    CapacityPacketsRun (capacityPacketsCfg (some (.read .row)) {context := context.reverse,archive := word.reverse})
      (haltList steinerUnaryWeightedCapacityPacketsMachine word) (context.length+word.length+3) := by
  have endRows := capacityPacketsOne (capacityPacketsEndRows context.reverse word.reverse)
  have replay := capacityPacketsMove .finish word.reverse {context := context.reverse}
  have clear := capacityPacketsMove .clearContext context.reverse {answer := word}
  simp only [capacityPacketsSource,capacityPacketsAfter,capacityPacketsDestination,capacityPacketsPut,capacityPacketsGet,capacityPacketsPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.length_reverse,List.reverse_reverse] at replay clear
  rw [capacityPacketsHalt]
  exact capacityPacketsWithin (capacityPacketsThen (capacityPacketsThen endRows replay) clear) (by omega)

private theorem capacityPacketsFrameLength {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ)
    (row : BinaryWeightedPairRow (Fin n)) :
    (encodeSteinerUnaryWeightedCapacityFrame free ceiling supply row).length =
      (capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply)).length+
        (capacityPacketsState (encodeSteinerUnaryWeightedStateRow row)).length := by
  have exact := congrArg List.length (capacityPacketsFrame free ceiling supply row)
  simpa only [capacityPacketsWrap,List.length_map,List.length_append] using exact

private noncomputable def capacityPacketsRunRows {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ)
    (rows : List (BinaryWeightedPairRow (Fin n))) (archive : List CapacityPacketsSymbol) (X : ℕ)
    (fits : (capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply)).length+
      (capacityPacketsState (encodeSteinerUnaryWeightedStateTable rows)).length+1 ≤ X) :
    let C := (capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply)).reverse
    CapacityPacketsRun (capacityPacketsCfg (some (.read .row)) {
        input := capacityPacketsState (encodeSteinerUnaryWeightedStateTable rows)
        context := C
        archive := archive })
      (capacityPacketsCfg (some (.read .row)) {
        context := C
        archive := (steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows).reverse++archive }) (rows.length*(9*X+31)) := by
  induction rows generalizing archive with
  | nil =>
    simp only [encodeSteinerUnaryWeightedStateTable,steinerUnaryWeightedCapacityPacketsAnswer,capacityPacketsState,List.flatMap_nil,
      List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_mul]
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons row rows ih =>
    let C := capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply)
    let R := capacityPacketsState (encodeSteinerUnaryWeightedStateRow row)
    let I := capacityPacketsState (encodeSteinerUnaryWeightedStateTable rows)
    let O := capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityRow free ceiling supply row)
    have bound : C.length+R.length+I.length+2 ≤ X := by
      rw [capacityPacketsStoredCons] at fits
      simp only [List.length_append,List.length_cons] at fits
      change C.length+(R.length+(I.length+1))+1 ≤ X at fits
      omega
    have next := capacityPacketsRunRow free ceiling supply row I archive X
      (by rw [capacityPacketsFrameLength]; change C.length+R.length ≤ X; omega)
    have tail := ih ((O++[capacityPacketsMark]).reverse++archive) (by change C.length+I.length+1 ≤ X; omega)
    have run := capacityPacketsThen next tail
    dsimp only
    rw [capacityPacketsStoredCons]
    simp only [steinerUnaryWeightedCapacityPacketsAnswer,List.flatMap_cons,List.reverse_append,List.append_assoc] at run ⊢
    apply capacityPacketsWithin run
    let allowance := 9*X+31
    change allowance+rows.length*allowance ≤ (rows.length+1)*allowance
    rw [Nat.succ_mul]
    omega

private theorem capacityPacketsRowsCount {n : ℕ} (rows : List (BinaryWeightedPairRow (Fin n))) :
    rows.length ≤ (capacityPacketsState (encodeSteinerUnaryWeightedStateTable rows)).length := by
  induction rows with
  | nil => exact le_rfl
  | cons row rows ih =>
    simp only [capacityPacketsStoredCons,List.length_append,List.length_cons]
    omega

private theorem capacityPacketsOutputBound {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ)
    (rows : List (BinaryWeightedPairRow (Fin n))) (X : ℕ)
    (fits : (capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply)).length+
      (capacityPacketsState (encodeSteinerUnaryWeightedStateTable rows)).length+1 ≤ X) :
    (steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows).length ≤ rows.length*(2*X+6) := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rows ih =>
    let C := capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply)
    let R := capacityPacketsState (encodeSteinerUnaryWeightedStateRow row)
    let I := capacityPacketsState (encodeSteinerUnaryWeightedStateTable rows)
    let O := capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityRow free ceiling supply row)
    have bound : C.length+R.length+I.length+2 ≤ X := by
      rw [capacityPacketsStoredCons] at fits
      simp only [List.length_append,List.length_cons] at fits
      change C.length+(R.length+(I.length+1))+1 ≤ X at fits
      omega
    have input := capacityPacketsFrameLength free ceiling supply row
    have outputRaw := steinerUnaryWeightedCapacityFrameAnswer_length_le free ceiling supply row
    rw [input] at outputRaw
    have output : O.length ≤ 2*(C.length+R.length)+5 := by
      simpa only [O,capacityPacketsWrap,List.length_map,C,R] using outputRaw
    have tail := ih (by change C.length+I.length+1 ≤ X; omega)
    let allowance := 2*X+6
    simp only [steinerUnaryWeightedCapacityPacketsAnswer,List.flatMap_cons,List.length_append,List.length_singleton]
    change O.length+1+(steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows).length ≤ (rows.length+1)*allowance
    rw [Nat.succ_mul]
    change (steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows).length ≤ rows.length*allowance at tail
    have head : O.length+1 ≤ allowance := by change O.length+1 ≤ 2*X+6; omega
    omega

/-- The ordered requests have a uniform quadratic length bound in the compact supplied frame. -/
theorem steinerUnaryWeightedCapacityPacketsAnswer_length_le {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    let X := (encodeSteinerUnaryWeightedCapacityPackets free ceiling supply rows).length
    (steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows).length ≤ X*(2*X+6) := by
  let C := capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply)
  let R := capacityPacketsState (encodeSteinerUnaryWeightedStateTable rows)
  let X := (encodeSteinerUnaryWeightedCapacityPackets free ceiling supply rows).length
  have size : X = C.length+R.length+1 := by
    change (C++capacityPacketsMark::R).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have count : rows.length ≤ X := (capacityPacketsRowsCount rows).trans (by change R.length ≤ X; omega)
  have out := capacityPacketsOutputBound free ceiling supply rows X (by change C.length+R.length+1 ≤ X; omega)
  exact out.trans (Nat.mul_le_mul_right _ count)

/-- The native clock includes building each request, copying the shared context and returning all packets. -/
def steinerUnaryWeightedCapacityPacketsTime (size : ℕ) : ℕ := size*(11*size+37)+2*size+4

/-- Reconstruct the complete ordered packet stream natively from the stored table. -/
noncomputable def steinerUnaryWeightedCapacityPacketsMachine_run {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    let input := encodeSteinerUnaryWeightedCapacityPackets free ceiling supply rows
    TM2OutputsInTime steinerUnaryWeightedCapacityPacketsMachine input (some (steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows))
      (steinerUnaryWeightedCapacityPacketsTime input.length) := by
  let C := capacityPacketsWrap (encodeSteinerUnaryWeightedCapacityContext free ceiling supply)
  let R := capacityPacketsState (encodeSteinerUnaryWeightedStateTable rows)
  let O := steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows
  let X := (encodeSteinerUnaryWeightedCapacityPackets free ceiling supply rows).length
  have size : X = C.length+R.length+1 := by
    change (C++capacityPacketsMark::R).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have setup := capacityPacketsPrepare free ceiling supply rows
  have scan := capacityPacketsRunRows free ceiling supply rows [] X (by change C.length+R.length+1 ≤ X; omega)
  have finish := capacityPacketsFinish C O
  simp only [List.append_nil] at scan
  have run := capacityPacketsThen (capacityPacketsThen setup scan) finish
  have count : rows.length ≤ X := (capacityPacketsRowsCount rows).trans (by change R.length ≤ X; omega)
  have calls := Nat.mul_le_mul_right (9*X+31) count
  have output : O.length ≤ X*(2*X+6) := steinerUnaryWeightedCapacityPacketsAnswer_length_le free ceiling supply rows
  have budget : X*(9*X+31)+X*(2*X+6) = X*(11*X+37) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  dsimp only
  apply capacityPacketsWithin run
  change C.length+1+rows.length*(9*X+31)+(C.length+O.length+3) ≤ X*(11*X+37)+2*X+4
  omega

/-- Constructing the packets from the compact table has a uniform native quadratic bound. -/
noncomputable def steinerUnaryWeightedCapacityPacketsMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List (Fin n × Fin n) × List Bool × ℕ × List (BinaryWeightedPairRow (Fin n)) =>
        encodeSteinerUnaryWeightedCapacityPackets request.2.1 request.2.2.1 request.2.2.2.1 request.2.2.2.2)
      id (fun request => steinerUnaryWeightedCapacityPacketsAnswer request.2.1 request.2.2.1 request.2.2.2.1 request.2.2.2.2) where
  tm := steinerUnaryWeightedCapacityPacketsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*(Polynomial.C 11*Polynomial.X+Polynomial.C 37)+Polynomial.C 2*Polynomial.X+Polynomial.C 4
  outputsFun request := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_add,
      steinerUnaryWeightedCapacityPacketsTime] using
      steinerUnaryWeightedCapacityPacketsMachine_run request.2.1 request.2.2.1 request.2.2.2.1 request.2.2.2.2

end OnlineReachabilityPreservers
