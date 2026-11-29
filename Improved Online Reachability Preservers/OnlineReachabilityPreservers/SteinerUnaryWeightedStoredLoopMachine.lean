import OnlineReachabilityPreservers.SteinerUnaryWeightedStoredBounds
import OnlineReachabilityPreservers.SteinerUnaryWeightedStoredStepMachine

/-! Repeat native weighted steps with a unary round budget and an ordered cut history. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Stop when covered or out of rounds, retaining the current table and chronological cuts. -/
def steinerWeightedStoredLoopRows {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply : ℕ) : ℕ → List (BinaryWeightedPairRow (Fin n)) →
      List (BinaryWeightedPairRow (Fin n)) × List (List (Fin n × Fin n))
  | 0, rows => (rows,[])
  | fuel+1, rows =>
    match steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
    | none => (rows,[])
    | some cut =>
      let tail := steinerWeightedStoredLoopRows arcs free ceiling source target supply fuel (steinerChargeWeightedStateRows cut rows)
      (tail.1,cut::tail.2)

theorem steinerChargeWeightedStateRows_labels {n : ℕ} (cut : List (Fin n × Fin n)) (rows : List (BinaryWeightedPairRow (Fin n)))
    (code : Fin n → List Bool) (matching : ∀ row ∈ rows, row.labels = (code row.arc.1,code row.arc.2)) :
    ∀ row ∈ steinerChargeWeightedStateRows cut rows, row.labels = (code row.arc.1,code row.arc.2) := by
  intro row member
  obtain ⟨old,present,rfl⟩ := List.mem_map.mp member
  have exact := matching old present
  unfold steinerChargeWeightedStateRow
  split
  · cases old.paid with
    | none => exact exact
    | some pair => obtain ⟨cost,state⟩ := pair; exact exact
  · exact exact

/-- The exact table and each ordered cut agree with the metered weighted loop. -/
theorem steinerWeightedStoredLoopRows_binary {n labels : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply fuel : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) (code : Fin n → List Bool)
    (injective : Function.Injective code) (bounded : ∀ v, (code v).length ≤ labels)
    (matching : ∀ row ∈ rows, row.labels = (code row.arc.1,code row.arc.2)) :
    let out := steinerWeightedStoredLoopRows arcs free ceiling source target supply fuel rows
    (binaryWeightedCoverLoopWithWork (binaryEncodeArcs code arcs) (binaryEncodeArcs code free) ceiling
      (code source) (code target) n supply fuel rows).1 = (out.1,out.2.map (binaryEncodeArcs code)) := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih =>
    unfold steinerWeightedStoredLoopRows binaryWeightedCoverLoopWithWork
    dsimp only
    rw [steinerWeightedSeparatorRows_binary arcs free ceiling rows source target supply code injective bounded matching]
    cases found : steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
    | none => rfl
    | some cut =>
      let next := steinerChargeWeightedStateRows cut rows
      have advance := steinerChargeWeightedStateRows_binary cut rows code injective bounded matching
      have tail := ih next (steinerChargeWeightedStateRows_labels cut rows code matching)
      simp only [Option.map_some]
      rw [advance]
      change ((binaryWeightedCoverLoopWithWork (binaryEncodeArcs code arcs) (binaryEncodeArcs code free) ceiling
        (code source) (code target) n supply fuel next).1.1,
        binaryEncodeArcs code cut::(binaryWeightedCoverLoopWithWork (binaryEncodeArcs code arcs) (binaryEncodeArcs code free) ceiling
          (code source) (code target) n supply fuel next).1.2) = _
      rw [tail]
      rfl

/-- The last table is exactly the chronological fold of the reported cut updates. -/
theorem steinerWeightedStoredLoopRows_table {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply fuel : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    let out := steinerWeightedStoredLoopRows arcs free ceiling source target supply fuel rows
    out.1 = out.2.foldl (fun table cut => steinerChargeWeightedStateRows cut table) rows := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih =>
    unfold steinerWeightedStoredLoopRows
    cases steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
    | none => rfl
    | some cut => exact ih (steinerChargeWeightedStateRows cut rows)

/-- Each remaining round contributes at most one reported cut. -/
theorem steinerWeightedStoredLoopRows_count {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply fuel : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    (steinerWeightedStoredLoopRows arcs free ceiling source target supply fuel rows).2.length ≤ fuel := by
  induction fuel generalizing rows with
  | zero => exact le_rfl
  | succ fuel ih =>
    unfold steinerWeightedStoredLoopRows
    cases steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
    | none => exact Nat.zero_le _
    | some cut => exact Nat.succ_le_succ (ih (steinerChargeWeightedStateRows cut rows))

/-- An extra symbol separates the unary budget, fixed fields, and current table. -/
abbrev SteinerWeightedStoredLoopSymbol := Unit ⊕ SteinerWeightedStoredStepSymbol
private abbrev StoredLoopSymbol := SteinerWeightedStoredLoopSymbol
private def storedLoopMark : StoredLoopSymbol := Sum.inl ()
private def storedLoopReportBoundary : StoredLoopSymbol := Sum.inr (Sum.inl ())
private def storedLoopTally : StoredLoopSymbol := storedLoopReportBoundary
private def storedLoopWrap (raw : List SteinerWeightedStoredStepSymbol) : List StoredLoopSymbol := raw.map Sum.inr
private def storedLoopPrefix {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply : ℕ) : List StoredLoopSymbol :=
  storedLoopWrap (encodeSteinerUnaryWeightedStoredStep arcs free ceiling [] source target supply)

/-- Supply a unary step allowance, the fixed request fields and the compact current table. -/
def encodeSteinerUnaryWeightedStoredLoop {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply fuel : ℕ) : List SteinerWeightedStoredLoopSymbol :=
  List.replicate fuel storedLoopTally++storedLoopMark::
    (storedLoopPrefix arcs free ceiling source target supply++storedLoopMark::storedLoopWrap (steinerUnaryWeightedStoredStepTable rows))

/-- The fixed round budget and request fields end immediately before the stored table. -/
theorem encodeSteinerUnaryWeightedStoredLoop_append {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply fuel : ℕ) :
    encodeSteinerUnaryWeightedStoredLoop arcs free ceiling rows source target supply fuel =
      encodeSteinerUnaryWeightedStoredLoop arcs free ceiling [] source target supply fuel++
        (steinerUnaryWeightedStoredStepTable rows).map Sum.inr := by
  let B := List.replicate fuel storedLoopTally
  let F := storedLoopPrefix arcs free ceiling source target supply
  let S := storedLoopWrap (steinerUnaryWeightedStoredStepTable rows)
  change B++storedLoopMark::(F++storedLoopMark::S) = (B++storedLoopMark::(F++[storedLoopMark]))++S
  simp only [List.append_assoc,List.cons_append,List.nil_append]

private def storedLoopCutRecord {n : ℕ} (cut : List (Fin n × Fin n)) : List StoredLoopSymbol :=
  storedLoopWrap (steinerUnaryWeightedStoredStepReport cut)++[storedLoopMark]

/-- Keep the complete chronological report stream and the final compact table. -/
def steinerUnaryWeightedStoredLoopAnswer {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply fuel : ℕ) : List SteinerWeightedStoredLoopSymbol :=
  let result := steinerWeightedStoredLoopRows arcs free ceiling source target supply fuel rows
  result.2.flatMap storedLoopCutRecord++storedLoopMark::storedLoopWrap (steinerUnaryWeightedStoredStepTable result.1)

private abbrev StoredLoopChild := steinerUnaryWeightedStoredStepMachine
private instance : Fintype StoredLoopChild.Λ := StoredLoopChild.ΛFin
private instance : Fintype StoredLoopChild.σ := StoredLoopChild.σFin

private inductive StoredLoopField where
  | fuel | fixed
  deriving DecidableEq

private instance : Fintype StoredLoopField where
  elems := {.fuel,.fixed}
  complete := by intro field; cases field <;> simp

private inductive StoredLoopMove where
  | parkCurrent | sendCurrent | copyFixed | restoreFixed | parkResult (advance : Bool) | restoreResult (advance : Bool)
  | parkFinal | returnFinal | returnHistory | clearFuel | clearFixed
  deriving DecidableEq

private instance : Fintype StoredLoopMove where
  elems := {.parkCurrent,.sendCurrent,.copyFixed,.restoreFixed,.parkResult false,.parkResult true,.restoreResult false,.restoreResult true,
    .parkFinal,.returnFinal,.returnHistory,.clearFuel,.clearFixed}
  complete := by
    intro part
    cases part <;> simp

private inductive StoredLoopLabel where
  | read (field : StoredLoopField) | fuel | inspect | report | seal | move (part : StoredLoopMove)
  | child (label : StoredLoopChild.Λ)
  deriving Fintype

private inductive StoredLoopPort where
  | request | reply | table | answer | fuel | fixed | replay | staged | history
  deriving DecidableEq

private def storedLoopSlot : StoredLoopPort → Fin 66
  | .request => 52
  | .reply => 53
  | .table => 59
  | .answer => 60
  | .fuel => 61
  | .fixed => 62
  | .replay => 63
  | .staged => 64
  | .history => 65

private abbrev StoredLoopRegister := Option StoredLoopSymbol × StoredLoopChild.σ
private abbrev StoredLoopCode := StackMachineTag.Program (Fin 66) StoredLoopSymbol StoredLoopLabel StoredLoopRegister

private def storedLoopInitial : StoredLoopRegister := (none,StoredLoopChild.initialState)
private def storedLoopNext (label : StoredLoopLabel) : StoredLoopCode := load (fun _ => storedLoopInitial) (goto fun _ => label)
private def storedLoopStop : StoredLoopCode := load (fun _ => storedLoopInitial) halt
private def storedLoopPop (port : StoredLoopPort) (rest : StoredLoopCode) : StoredLoopCode :=
  pop (storedLoopSlot port) (fun _ s => (s,StoredLoopChild.initialState)) rest
private def storedLoopKeep (ports : List StoredLoopPort) (rest : StoredLoopCode) : StoredLoopCode :=
  ports.foldr (fun port code => push (storedLoopSlot port) (fun r => r.1.getD storedLoopMark) code) rest

private def storedLoopChildStart : StoredLoopLabel := .child StoredLoopChild.main

private def storedLoopReadPort : StoredLoopField → StoredLoopPort
  | .fuel => .fuel
  | .fixed => .fixed

private def storedLoopReadRest (field : StoredLoopField) : List StoredLoopPort := [storedLoopReadPort field]

private def storedLoopReadNext : StoredLoopField → StoredLoopLabel
  | .fuel => .read .fixed
  | .fixed => .fuel

private def storedLoopSource : StoredLoopMove → StoredLoopPort
  | .parkCurrent | .parkFinal => .table
  | .sendCurrent | .restoreResult _ | .returnFinal => .staged
  | .copyFixed | .clearFixed => .fixed
  | .restoreFixed => .replay
  | .parkResult _ => .reply
  | .returnHistory => .history
  | .clearFuel => .fuel

private def storedLoopDestination : StoredLoopMove → List StoredLoopPort
  | .parkCurrent | .parkResult _ | .parkFinal => [.staged]
  | .sendCurrent => [.request]
  | .copyFixed => [.request,.replay]
  | .restoreFixed => [.fixed]
  | .restoreResult _ => [.table]
  | .returnFinal | .returnHistory => [.answer]
  | .clearFuel | .clearFixed => []

private def storedLoopAfter : StoredLoopMove → Option StoredLoopLabel
  | .parkCurrent => some (.move .sendCurrent)
  | .sendCurrent => some (.move .copyFixed)
  | .copyFixed => some (.move .restoreFixed)
  | .restoreFixed => some storedLoopChildStart
  | .parkResult advance => some (.move (.restoreResult advance))
  | .restoreResult true => some .fuel
  | .restoreResult false => some (.move .parkFinal)
  | .parkFinal => some (.move .returnFinal)
  | .returnFinal => some .seal
  | .returnHistory => some (.move .clearFuel)
  | .clearFuel => some (.move .clearFixed)
  | .clearFixed => none

private def storedLoopTag :
    StackMachineTag SteinerWeightedStoredStepSymbol StoredLoopSymbol StoredLoopChild.Λ StoredLoopLabel StoredLoopChild.σ
      StoredLoopRegister where
  writeSymbol := Sum.inr
  readSymbol
    | .inl () => none
    | .inr raw => some raw
  writeRegister r := (none,r)
  readRegister r := r.2
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def storedLoopSlots : Fin 59 ↪ Fin 66 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 66 → ℕ) same)

private def storedLoopIsMark : Option StoredLoopSymbol → Bool
  | some (.inl ()) => true
  | _ => false

private def storedLoopIsReportBoundary : Option StoredLoopSymbol → Bool
  | some (.inr (.inl ())) => true
  | _ => false

private def storedLoopProgram : StoredLoopLabel → StoredLoopCode
  | .read field => storedLoopPop .table <|
      branch (fun r => r.1.isSome)
        (branch (fun r => storedLoopIsMark r.1) (storedLoopNext (storedLoopReadNext field))
          (storedLoopKeep (storedLoopReadRest field) (storedLoopNext (.read field))))
        storedLoopStop
  | .fuel => storedLoopPop .fuel <|
      branch (fun r => r.1.isSome) (storedLoopNext (.move .parkCurrent)) (storedLoopNext (.move .parkFinal))
  | .inspect => storedLoopPop .reply <|
      branch (fun r => r.1.isSome)
        (branch (fun r => storedLoopIsReportBoundary r.1) (storedLoopNext (.move (.parkResult false)))
          (storedLoopKeep [.history] (storedLoopNext .report)))
        storedLoopStop
  | .report => storedLoopPop .reply <|
      branch (fun r => r.1.isSome)
        (branch (fun r => storedLoopIsReportBoundary r.1)
          (push (storedLoopSlot .history) (fun _ => storedLoopMark) (storedLoopNext (.move (.parkResult true))))
          (storedLoopKeep [.history] (storedLoopNext .report)))
        storedLoopStop
  | .seal => push (storedLoopSlot .answer) (fun _ => storedLoopMark) (storedLoopNext (.move .returnHistory))
  | .move part => storedLoopPop (storedLoopSource part) <|
      branch (fun r => r.1.isSome) (storedLoopKeep (storedLoopDestination part) (storedLoopNext (.move part)))
        ((storedLoopAfter part).elim storedLoopStop storedLoopNext)
  | .child label => StackIndexEmbedding.statement storedLoopSlots
      (storedLoopTag.returningStatement .inspect (StoredLoopChild.m label))

/-- Repeat the exact native weighted step and record each reported cut in chronological order. -/
abbrev steinerUnaryWeightedStoredLoopMachine : FinTM2 where
  K := Fin 66
  k₀ := 59
  k₁ := 60
  Γ _ := StoredLoopSymbol
  Λ := StoredLoopLabel
  main := .read .fuel
  σ := StoredLoopRegister
  initialState := storedLoopInitial
  m := storedLoopProgram

@[ext]
private structure StoredLoopWords where
  request : List StoredLoopSymbol := []
  reply : List StoredLoopSymbol := []
  table : List StoredLoopSymbol := []
  answer : List StoredLoopSymbol := []
  fuel : List StoredLoopSymbol := []
  fixed : List StoredLoopSymbol := []
  replay : List StoredLoopSymbol := []
  staged : List StoredLoopSymbol := []
  history : List StoredLoopSymbol := []

private def storedLoopGet (words : StoredLoopWords) : StoredLoopPort → List StoredLoopSymbol
  | .request => words.request
  | .reply => words.reply
  | .table => words.table
  | .answer => words.answer
  | .fuel => words.fuel
  | .fixed => words.fixed
  | .replay => words.replay
  | .staged => words.staged
  | .history => words.history

private def storedLoopPut (words : StoredLoopWords) (port : StoredLoopPort) (data : List StoredLoopSymbol) : StoredLoopWords :=
  match port with
  | .request => {words with request := data}
  | .reply => {words with reply := data}
  | .table => {words with table := data}
  | .answer => {words with answer := data}
  | .fuel => {words with fuel := data}
  | .fixed => {words with fixed := data}
  | .replay => {words with replay := data}
  | .staged => {words with staged := data}
  | .history => {words with history := data}

private def storedLoopTapes (words : StoredLoopWords) (i : Fin 66) : List StoredLoopSymbol :=
  if i = 52 then words.request else if i = 53 then words.reply else if i = 59 then words.table else
  if i = 60 then words.answer else if i = 61 then words.fuel else if i = 62 then words.fixed else
  if i = 63 then words.replay else if i = 64 then words.staged else if i = 65 then words.history else []

private def storedLoopCfg (label : Option StoredLoopLabel) (words : StoredLoopWords) : steinerUnaryWeightedStoredLoopMachine.Cfg :=
  ⟨label,storedLoopInitial,storedLoopTapes words⟩
private abbrev StoredLoopRun (a b : steinerUnaryWeightedStoredLoopMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedStoredLoopMachine.step a (some b) time

private def storedLoopOne {a b : steinerUnaryWeightedStoredLoopMachine.Cfg}
    (step : steinerUnaryWeightedStoredLoopMachine.step a = some b) : StoredLoopRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def storedLoopThen {a b c : steinerUnaryWeightedStoredLoopMachine.Cfg} {x y : ℕ}
    (first : StoredLoopRun a b x) (second : StoredLoopRun b c y) : StoredLoopRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def storedLoopWithin {a b : steinerUnaryWeightedStoredLoopMachine.Cfg} {x y : ℕ}
    (run : StoredLoopRun a b x) (fits : x ≤ y) : StoredLoopRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem storedLoopTapeRead (words : StoredLoopWords) (port : StoredLoopPort) :
    storedLoopTapes words (storedLoopSlot port) = storedLoopGet words port := by
  cases port <;> rfl

private theorem storedLoopTapeWrite (words : StoredLoopWords) (port : StoredLoopPort) (data : List StoredLoopSymbol) :
    Function.update (storedLoopTapes words) (storedLoopSlot port) data =
      storedLoopTapes (storedLoopPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem storedLoopGetPut (words : StoredLoopWords) (port read : StoredLoopPort) (data : List StoredLoopSymbol) :
    storedLoopGet (storedLoopPut words port data) read = if read = port then data else storedLoopGet words read := by
  cases port <;> cases read <;> rfl

private theorem storedLoopPutPut (words : StoredLoopWords) (port : StoredLoopPort)
    (first second : List StoredLoopSymbol) :
    storedLoopPut (storedLoopPut words port first) port second = storedLoopPut words port second := by
  cases port <;> rfl

private theorem storedLoopWordsEq {a b : StoredLoopWords} (equal : ∀ port, storedLoopGet a port = storedLoopGet b port) :
    a = b :=
  StoredLoopWords.ext
    (equal .request) (equal .reply) (equal .table) (equal .answer) (equal .fuel) (equal .fixed) (equal .replay) (equal .staged) (equal .history)

private def storedLoopPrepend (ports : List StoredLoopPort) (data : List StoredLoopSymbol)
    (words : StoredLoopWords) : StoredLoopWords :=
  ports.foldl (fun ws port => storedLoopPut ws port (data++storedLoopGet ws port)) words

private theorem storedLoopPrependRead (ports : List StoredLoopPort) (unique : ports.Nodup)
    (data : List StoredLoopSymbol) (words : StoredLoopWords) (port : StoredLoopPort) :
    storedLoopGet (storedLoopPrepend ports data words) port =
      if port ∈ ports then data++storedLoopGet words port else storedLoopGet words port := by
  induction ports generalizing words with
  | nil => simp [storedLoopPrepend]
  | cons first rest ih =>
    let next := storedLoopPut words first (data++storedLoopGet words first)
    have separate := List.nodup_cons.mp unique
    change storedLoopGet (storedLoopPrepend rest data next) port =
      if port ∈ first::rest then data++storedLoopGet words port else storedLoopGet words port
    rw [ih separate.2,storedLoopGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem storedLoopPrependEmpty (ports : List StoredLoopPort) (unique : ports.Nodup) (words : StoredLoopWords) :
    storedLoopPrepend ports [] words = words := by
  apply storedLoopWordsEq
  intro port
  simp only [storedLoopPrependRead ports unique,List.nil_append,ite_self]

private theorem storedLoopPrependAppend (ports : List StoredLoopPort) (unique : ports.Nodup)
    (first second : List StoredLoopSymbol) (words : StoredLoopWords) :
    storedLoopPrepend ports first (storedLoopPrepend ports second words) = storedLoopPrepend ports (first++second) words := by
  apply storedLoopWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [storedLoopPrependRead ports unique,present,List.append_assoc]

private theorem storedLoopPrependWrite (ports : List StoredLoopPort) (unique : ports.Nodup)
    (part : StoredLoopPort) (apart : part ∉ ports) (prefixWord data : List StoredLoopSymbol) (words : StoredLoopWords) :
    storedLoopPrepend ports prefixWord (storedLoopPut words part data) =
      storedLoopPut (storedLoopPrepend ports prefixWord words) part data := by
  apply storedLoopWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [storedLoopPrependRead ports unique,storedLoopGetPut,apart]
  · simp [storedLoopPrependRead ports unique,storedLoopGetPut,same]

private theorem storedLoopKeepStepAux (ports : List StoredLoopPort) (symbol : StoredLoopSymbol)
    (rest : StoredLoopCode) (words : StoredLoopWords) :
    TM2.stepAux (storedLoopKeep ports rest)
        (some symbol,StoredLoopChild.initialState)
        (storedLoopTapes words) =
      TM2.stepAux rest
        (some symbol,StoredLoopChild.initialState)
        (storedLoopTapes (storedLoopPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (storedLoopKeep ports rest) _ (Function.update (storedLoopTapes words) (storedLoopSlot port)
        (symbol::storedLoopTapes words (storedLoopSlot port))) = _
    rw [storedLoopTapeRead,storedLoopTapeWrite]
    exact ih _

private theorem storedLoopMoveUnique (part : StoredLoopMove) : (storedLoopDestination part).Nodup := by
  cases part <;> decide +revert

private theorem storedLoopMoveApart (part : StoredLoopMove) : storedLoopSource part ∉ storedLoopDestination part := by
  cases part <;> decide +revert

private theorem storedLoopMoveOne (part : StoredLoopMove) (symbol : StoredLoopSymbol) (tail : List StoredLoopSymbol)
    (words : StoredLoopWords) :
    steinerUnaryWeightedStoredLoopMachine.step
      (storedLoopCfg (some (.move part)) (storedLoopPut words (storedLoopSource part) (symbol::tail))) =
      some (storedLoopCfg (some (.move part))
        (storedLoopPut (storedLoopPrepend (storedLoopDestination part) [symbol] words) (storedLoopSource part) tail)) := by
  change some (TM2.stepAux (storedLoopProgram (.move part)) storedLoopInitial
    (storedLoopTapes (storedLoopPut words (storedLoopSource part) (symbol::tail)))) = _
  simp only [storedLoopProgram,storedLoopPop,TM2.stepAux,storedLoopTapeRead,storedLoopGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,storedLoopTapeWrite,storedLoopPutPut]
  rw [storedLoopKeepStepAux,storedLoopPrependWrite _ (storedLoopMoveUnique part) _ (storedLoopMoveApart part)]
  rfl

private theorem storedLoopMoveLast (part : StoredLoopMove) (words : StoredLoopWords) :
    steinerUnaryWeightedStoredLoopMachine.step
      (storedLoopCfg (some (.move part)) (storedLoopPut words (storedLoopSource part) [])) =
      some (storedLoopCfg (storedLoopAfter part) (storedLoopPut words (storedLoopSource part) [])) := by
  change some (TM2.stepAux (storedLoopProgram (.move part)) storedLoopInitial
    (storedLoopTapes (storedLoopPut words (storedLoopSource part) []))) = _
  simp only [storedLoopProgram,storedLoopPop,TM2.stepAux,storedLoopTapeRead,storedLoopGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,storedLoopTapeWrite,storedLoopPutPut]
  cases storedLoopAfter part <;> rfl

private def storedLoopMove (part : StoredLoopMove) (word : List StoredLoopSymbol) (words : StoredLoopWords) :
    StoredLoopRun (storedLoopCfg (some (.move part)) (storedLoopPut words (storedLoopSource part) word))
      (storedLoopCfg (storedLoopAfter part) (storedLoopPut
        (storedLoopPrepend (storedLoopDestination part) word.reverse words) (storedLoopSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,storedLoopPrependEmpty _ (storedLoopMoveUnique part)]
    exact storedLoopOne (storedLoopMoveLast part words)
  | cons symbol word ih =>
    have first := storedLoopOne (storedLoopMoveOne part symbol word words)
    have all := storedLoopThen first (ih (storedLoopPrepend (storedLoopDestination part) [symbol] words))
    rw [storedLoopPrependAppend _ (storedLoopMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem storedLoopInit (word : List StoredLoopSymbol) :
    initList steinerUnaryWeightedStoredLoopMachine word = storedLoopCfg (some (.read .fuel)) {table := word} := by
  apply congrArg (fun stk : Fin 66 → List StoredLoopSymbol =>
    (⟨some (.read .fuel),storedLoopInitial,stk⟩ : steinerUnaryWeightedStoredLoopMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem storedLoopHalt (word : List StoredLoopSymbol) :
    haltList steinerUnaryWeightedStoredLoopMachine word = storedLoopCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 66 → List StoredLoopSymbol =>
    (⟨none,storedLoopInitial,stk⟩ : steinerUnaryWeightedStoredLoopMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem storedLoopMarkFalse {symbol : StoredLoopSymbol} (different : symbol ≠ storedLoopMark) :
    storedLoopIsMark (some symbol) = false := by
  cases symbol with
  | inl marker => cases marker; exact (different rfl).elim
  | inr raw => rfl

private theorem storedLoopReadUnique (field : StoredLoopField) : (storedLoopReadRest field).Nodup := by
  cases field <;> decide +revert

private theorem storedLoopReadApart (field : StoredLoopField) : .table ∉ storedLoopReadRest field := by
  cases field <;> decide +revert

private theorem storedLoopReadOne (field : StoredLoopField) (symbol : StoredLoopSymbol) (tail : List StoredLoopSymbol)
    (words : StoredLoopWords) (body : symbol ≠ storedLoopMark) :
    steinerUnaryWeightedStoredLoopMachine.step (storedLoopCfg (some (.read field))
        (storedLoopPut words (.table) (symbol::tail))) =
      some (storedLoopCfg (some (.read field))
        (storedLoopPut (storedLoopPrepend (storedLoopReadRest field) [symbol] words) (.table) tail)) := by
  change some (TM2.stepAux (storedLoopProgram (.read field)) storedLoopInitial
    (storedLoopTapes (storedLoopPut words (.table) (symbol::tail)))) = _
  simp only [storedLoopProgram,storedLoopPop,TM2.stepAux,storedLoopTapeRead,storedLoopGetPut,ite_true,storedLoopTapeWrite,
    storedLoopPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,storedLoopMarkFalse body,Bool.cond_false]
  rw [storedLoopKeepStepAux,storedLoopPrependWrite _ (storedLoopReadUnique field) _ (storedLoopReadApart field)]
  rfl

private theorem storedLoopReadLast (field : StoredLoopField) (tail : List StoredLoopSymbol) (words : StoredLoopWords) :
    steinerUnaryWeightedStoredLoopMachine.step (storedLoopCfg (some (.read field))
      (storedLoopPut words (.table) (storedLoopMark::tail))) =
      some (storedLoopCfg (some (storedLoopReadNext field)) (storedLoopPut words (.table) tail)) := by
  change some (TM2.stepAux (storedLoopProgram (.read field)) storedLoopInitial
    (storedLoopTapes (storedLoopPut words (.table) (storedLoopMark::tail)))) = _
  simp only [storedLoopProgram,storedLoopPop,TM2.stepAux,storedLoopTapeRead,storedLoopGetPut,ite_true,storedLoopTapeWrite,
    storedLoopPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,storedLoopIsMark]
  rfl

private def storedLoopScan (field : StoredLoopField) (word tail : List StoredLoopSymbol) (words : StoredLoopWords)
    (body : ∀ s ∈ word, s ≠ storedLoopMark) :
    StoredLoopRun (storedLoopCfg (some (.read field)) (storedLoopPut words (.table)
        (word++storedLoopMark::tail)))
      (storedLoopCfg (some (storedLoopReadNext field))
        (storedLoopPut (storedLoopPrepend (storedLoopReadRest field) word.reverse words) (.table) tail))
      (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,storedLoopPrependEmpty _ (storedLoopReadUnique field)]
    exact storedLoopOne (storedLoopReadLast field tail words)
  | cons symbol word ih =>
    have first := storedLoopOne (storedLoopReadOne field symbol (word++storedLoopMark::tail) words
      (body symbol List.mem_cons_self))
    have rest := ih (storedLoopPrepend (storedLoopReadRest field) [symbol] words)
      (fun s present => body s (List.mem_cons_of_mem _ present))
    have run := storedLoopThen first rest
    rw [storedLoopPrependAppend _ (storedLoopReadUnique field)] at run
    simpa only [List.cons_append,List.reverse_cons,List.length_cons,Nat.add_comm] using run

private theorem storedLoopFuelMore (fuel : ℕ) (words : StoredLoopWords) :
    steinerUnaryWeightedStoredLoopMachine.step (storedLoopCfg (some .fuel) {words with fuel := List.replicate (fuel+1) storedLoopTally}) =
      some (storedLoopCfg (some (.move .parkCurrent)) {words with fuel := List.replicate fuel storedLoopTally}) := by
  change some (TM2.stepAux (storedLoopProgram .fuel) storedLoopInitial
    (storedLoopTapes {words with fuel := List.replicate (fuel+1) storedLoopTally})) = _
  simp only [storedLoopProgram,storedLoopPop,TM2.stepAux,storedLoopTapeRead,storedLoopGet,storedLoopTapeWrite,storedLoopPut,
    List.replicate_succ,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
  rfl

private theorem storedLoopFuelEmpty (words : StoredLoopWords) :
    steinerUnaryWeightedStoredLoopMachine.step (storedLoopCfg (some .fuel) {words with fuel := []}) =
      some (storedLoopCfg (some (.move .parkFinal)) {words with fuel := []}) := by
  change some (TM2.stepAux (storedLoopProgram .fuel) storedLoopInitial (storedLoopTapes {words with fuel := []})) = _
  simp only [storedLoopProgram,storedLoopPop,TM2.stepAux,storedLoopTapeRead,storedLoopGet,storedLoopTapeWrite,storedLoopPut,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rfl

private theorem storedLoopReportSymbol (first : Bool) (symbol : StoredLoopSymbol) (tail : List StoredLoopSymbol)
    (words : StoredLoopWords) (safe : storedLoopIsReportBoundary (some symbol) = false) :
    steinerUnaryWeightedStoredLoopMachine.step (storedLoopCfg (some (if first then .inspect else .report)) {words with reply := symbol::tail}) =
      some (storedLoopCfg (some .report) {words with reply := tail,history := symbol::words.history}) := by
  change some (TM2.stepAux (storedLoopProgram (if first then .inspect else .report)) storedLoopInitial
    (storedLoopTapes {words with reply := symbol::tail})) = _
  cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true,storedLoopProgram,storedLoopPop,TM2.stepAux,storedLoopTapeRead,
    storedLoopGet,storedLoopTapeWrite,storedLoopPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,safe,Bool.cond_false] <;>
    rw [storedLoopKeepStepAux] <;> rfl

private theorem storedLoopReportEnd (first : Bool) (table : List StoredLoopSymbol) (words : StoredLoopWords) :
    steinerUnaryWeightedStoredLoopMachine.step (storedLoopCfg (some (if first then .inspect else .report))
      {words with reply := storedLoopReportBoundary::table}) =
      some (storedLoopCfg (some (.move (.parkResult (!first))))
        {words with reply := table,history := if first then words.history else storedLoopMark::words.history}) := by
  change some (TM2.stepAux (storedLoopProgram (if first then .inspect else .report)) storedLoopInitial
    (storedLoopTapes {words with reply := storedLoopReportBoundary::table})) = _
  cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true,storedLoopProgram,storedLoopPop,TM2.stepAux,storedLoopTapeRead,
    storedLoopGet,storedLoopTapeWrite,storedLoopPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,storedLoopReportBoundary,
    storedLoopIsReportBoundary] <;> rfl

private def storedLoopScanReport (report table : List StoredLoopSymbol) (words : StoredLoopWords)
    (safe : ∀ s ∈ report, storedLoopIsReportBoundary (some s) = false) :
    StoredLoopRun (storedLoopCfg (some .report) {words with reply := report++storedLoopReportBoundary::table})
      (storedLoopCfg (some (.move (.parkResult true)))
        {words with reply := table,history := storedLoopMark::(report.reverse++words.history)}) (report.length+1) := by
  induction report generalizing words with
  | nil => exact storedLoopOne (storedLoopReportEnd false table words)
  | cons symbol report ih =>
    have first := storedLoopOne (storedLoopReportSymbol false symbol (report++storedLoopReportBoundary::table) words
      (safe symbol List.mem_cons_self))
    have tail := ih {words with history := symbol::words.history} (fun s present => safe s (List.mem_cons_of_mem _ present))
    have run := storedLoopThen first tail
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact storedLoopWithin run (by omega)

private theorem storedLoopReportSafe {n : ℕ} (cut : List (Fin n × Fin n)) :
    ∀ s ∈ storedLoopWrap (steinerUnaryWeightedStoredStepReport cut), storedLoopIsReportBoundary (some s) = false := by
  intro s present
  obtain ⟨inner,inside,rfl⟩ := List.mem_map.mp present
  change inner ∈ Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))::
    (encodeSteinerUnaryCutRowStream cut).map (Sum.inr ∘ Sum.inr ∘ Sum.inr) at inside
  rcases List.mem_cons.mp inside with rfl | tail
  · rfl
  · obtain ⟨symbol,_,rfl⟩ := List.mem_map.mp tail
    rfl

private theorem storedLoopSeal (words : StoredLoopWords) :
    steinerUnaryWeightedStoredLoopMachine.step (storedLoopCfg (some .seal) words) =
      some (storedLoopCfg (some (.move .returnHistory)) {words with answer := storedLoopMark::words.answer}) := by
  change some (TM2.stepAux (storedLoopProgram .seal) storedLoopInitial (storedLoopTapes words)) = _
  simp only [storedLoopProgram,TM2.stepAux,storedLoopTapeRead,storedLoopGet,storedLoopTapeWrite,storedLoopPut]
  rfl

private theorem storedLoopPassive (fuel fixed history : List StoredLoopSymbol) (i : Fin 66) (below : i.val < 59) :
    storedLoopTapes {fuel := fuel,fixed := fixed,history := history} i = [] := by
  have notFuel : i ≠ (61 : Fin 66) := by intro same; rw [same] at below; omega
  have notFixed : i ≠ (62 : Fin 66) := by intro same; rw [same] at below; omega
  have notHistory : i ≠ (65 : Fin 66) := by intro same; rw [same] at below; omega
  simp [storedLoopTapes,notFuel,notFixed,notHistory]

private theorem storedLoopMount (fuel fixed history : List StoredLoopSymbol) (port : Fin 59) (hostPort : StoredLoopPort)
    (same : storedLoopSlots port = storedLoopSlot hostPort) (word : List SteinerWeightedStoredStepSymbol) (cfg : StoredLoopChild.Cfg)
    (label : StoredLoopLabel) (atLabel : (storedLoopTag.returningConfiguration .inspect cfg).l = some label)
    (atRegister : storedLoopTag.writeRegister cfg.var = storedLoopInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn storedLoopSlots storedLoopTag .inspect (storedLoopTapes {fuel := fuel,fixed := fixed,history := history}) cfg =
      storedLoopCfg (some label) (storedLoopPut {fuel := fuel,fixed := fixed,history := history} hostPort (storedLoopWrap word)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton storedLoopSlots storedLoopTag .inspect _
    (fun i => storedLoopPassive fuel fixed history _ i.isLt) cfg port word label _ atLabel atRegister atTapes,
    same,storedLoopTapeWrite]
  rfl

private noncomputable def storedLoopRunChild (fuel fixed history : List StoredLoopSymbol)
    {input output : List SteinerWeightedStoredStepSymbol} {time : ℕ} (run : TM2OutputsInTime StoredLoopChild input (some output) time) :
    StoredLoopRun (storedLoopCfg (some storedLoopChildStart) {request := storedLoopWrap input,fuel := fuel,fixed := fixed,history := history})
      (storedLoopCfg (some .inspect) {reply := storedLoopWrap output,fuel := fuel,fixed := fixed,history := history}) time := by
  have first := storedLoopMount fuel fixed history 52 .request rfl input (initList StoredLoopChild input) storedLoopChildStart
    rfl rfl (fun _ => rfl)
  have last := storedLoopMount fuel fixed history 53 .reply rfl output (haltList StoredLoopChild output) .inspect rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run storedLoopSlots storedLoopTag .inspect
    (storedLoopTapes {fuel := fuel,fixed := fixed,history := history}) (base := StoredLoopChild.m) (host := storedLoopProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted
private theorem storedLoopInputSafe (word : List SteinerWeightedStoredStepSymbol) : ∀ s ∈ storedLoopWrap word, s ≠ storedLoopMark := by
  intro s present same
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  cases same

private theorem storedLoopFuelSafe (fuel : ℕ) : ∀ s ∈ List.replicate fuel storedLoopTally, s ≠ storedLoopMark := by
  intro s present same
  obtain rfl := List.eq_of_mem_replicate present
  cases same

private def storedLoopPrepare (fuel : ℕ) (fixed : List SteinerWeightedStoredStepSymbol) (table : List StoredLoopSymbol) :
    let F := storedLoopWrap fixed
    let B := List.replicate fuel storedLoopTally
    StoredLoopRun (initList steinerUnaryWeightedStoredLoopMachine (B++storedLoopMark::(F++storedLoopMark::table)))
      (storedLoopCfg (some .fuel) {table := table,fuel := B,fixed := F.reverse}) (fuel+F.length+2) := by
  let F := storedLoopWrap fixed
  let B := List.replicate fuel storedLoopTally
  have budget := storedLoopScan .fuel B (F++storedLoopMark::table) {} (storedLoopFuelSafe fuel)
  have request := storedLoopScan .fixed F table {fuel := B} (storedLoopInputSafe fixed)
  simp only [storedLoopReadNext,storedLoopReadRest,storedLoopReadPort,storedLoopPut,storedLoopGet,storedLoopPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,B,List.reverse_replicate,List.length_replicate] at budget request
  dsimp only
  rw [storedLoopInit]
  apply storedLoopWithin (storedLoopThen budget request)
  change fuel+1+(F.length+1) ≤ fuel+F.length+2
  omega

private def storedLoopCall (fuel : ℕ) (fixed table history : List StoredLoopSymbol) :
    StoredLoopRun (storedLoopCfg (some .fuel) {
      table := table
      fuel := List.replicate (fuel+1) storedLoopTally
      fixed := fixed.reverse
      history := history })
      (storedLoopCfg (some storedLoopChildStart) {
        request := fixed++table
        fuel := List.replicate fuel storedLoopTally
        fixed := fixed.reverse
        history := history }) (2*fixed.length+2*table.length+5) := by
  let B := List.replicate fuel storedLoopTally
  let waiting : StoredLoopWords := {fuel := B,fixed := fixed.reverse,history := history}
  have reserve := storedLoopOne (storedLoopFuelMore fuel {waiting with table := table})
  have park := storedLoopMove .parkCurrent table waiting
  have feed := storedLoopMove .sendCurrent table.reverse waiting
  have context := storedLoopMove .copyFixed fixed.reverse {waiting with request := table}
  have putBack := storedLoopMove .restoreFixed fixed {fuel := B,history := history,request := fixed++table}
  simp only [storedLoopSource,storedLoopAfter,storedLoopDestination,storedLoopPut,storedLoopGet,storedLoopPrepend,
    waiting,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park feed context putBack
  have opening := storedLoopThen (storedLoopThen reserve park) feed
  have ending := storedLoopThen context putBack
  exact storedLoopWithin (storedLoopThen opening ending) (by omega)

private def storedLoopDeliver (advance : Bool) (table fuel fixed history : List StoredLoopSymbol) :
    StoredLoopRun (storedLoopCfg (some (.move (.parkResult advance))) {reply := table,fuel := fuel,fixed := fixed,history := history})
      (storedLoopCfg (some (if advance then .fuel else .move .parkFinal))
        {table := table,fuel := fuel,fixed := fixed,history := history}) (2*table.length+2) := by
  have park := storedLoopMove (.parkResult advance) table {fuel := fuel,fixed := fixed,history := history}
  have restore := storedLoopMove (.restoreResult advance) table.reverse {fuel := fuel,fixed := fixed,history := history}
  simp only [storedLoopSource,storedLoopAfter,storedLoopDestination,storedLoopPut,storedLoopGet,storedLoopPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park restore
  cases advance <;> exact storedLoopWithin (storedLoopThen park restore) (by omega)

private def storedLoopCovered (table fuel fixed history : List StoredLoopSymbol) :
    StoredLoopRun (storedLoopCfg (some .inspect) {reply := storedLoopReportBoundary::table,fuel := fuel,fixed := fixed,history := history})
      (storedLoopCfg (some (.move .parkFinal)) {table := table,fuel := fuel,fixed := fixed,history := history}) (2*table.length+3) := by
  have first := storedLoopOne (storedLoopReportEnd true table {fuel := fuel,fixed := fixed,history := history})
  have last := storedLoopDeliver false table fuel fixed history
  exact storedLoopWithin (storedLoopThen first last) (by omega)

private def storedLoopReported {n : ℕ} (cut : List (Fin n × Fin n)) (table fuel fixed history : List StoredLoopSymbol) :
    let report := storedLoopWrap (steinerUnaryWeightedStoredStepReport cut)
    StoredLoopRun (storedLoopCfg (some .inspect) {reply := report++storedLoopReportBoundary::table,fuel := fuel,fixed := fixed,history := history})
      (storedLoopCfg (some .fuel) {table := table,fuel := fuel,fixed := fixed,history := (storedLoopCutRecord cut).reverse++history})
      (report.length+2*table.length+3) := by
  let R := storedLoopWrap (steinerUnaryWeightedStoredStepReport cut)
  let first : StoredLoopSymbol := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
  let tail := storedLoopWrap ((encodeSteinerUnaryCutRowStream cut).map (Sum.inr ∘ Sum.inr ∘ Sum.inr))
  have shape : R = first::tail := rfl
  have safe := storedLoopReportSafe cut
  change ∀ s ∈ R, _ at safe
  rw [shape] at safe
  have inspect := storedLoopOne (storedLoopReportSymbol true first (tail++storedLoopReportBoundary::table)
    {fuel := fuel,fixed := fixed,history := history} (safe first List.mem_cons_self))
  have last := storedLoopScanReport tail table {fuel := fuel,fixed := fixed,history := first::history}
    (fun s present => safe s (List.mem_cons_of_mem _ present))
  have complete := storedLoopThen inspect last
  have frame : (storedLoopCutRecord cut).reverse++history = storedLoopMark::(tail.reverse++first::history) := by
    change (R++[storedLoopMark]).reverse++history = _
    rw [shape]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,List.append_assoc]
  have restore := storedLoopDeliver true table fuel fixed ((storedLoopCutRecord cut).reverse++history)
  rw [frame] at restore
  have run := storedLoopThen complete restore
  dsimp only
  change StoredLoopRun (storedLoopCfg (some .inspect) {reply := R++storedLoopReportBoundary::table,fuel := fuel,fixed := fixed,history := history})
    (storedLoopCfg (some .fuel) {table := table,fuel := fuel,fixed := fixed,history := (storedLoopCutRecord cut).reverse++history}) _
  rw [shape,frame]
  apply storedLoopWithin run
  change 1+(tail.length+1)+(2*table.length+2) ≤ R.length+2*table.length+3
  have reportSize : R.length = tail.length+1 := by rw [shape]; rfl
  omega

private def storedLoopFinish (table history fixed : List StoredLoopSymbol) (fuel : ℕ) :
    StoredLoopRun (storedLoopCfg (some (.move .parkFinal)) {
      table := table
      history := history.reverse
      fixed := fixed.reverse
      fuel := List.replicate fuel storedLoopTally })
      (haltList steinerUnaryWeightedStoredLoopMachine (history++storedLoopMark::table))
      (2*table.length+history.length+fixed.length+fuel+6) := by
  let B := List.replicate fuel storedLoopTally
  let waiting : StoredLoopWords := {history := history.reverse,fixed := fixed.reverse,fuel := B}
  have park := storedLoopMove .parkFinal table waiting
  have restore := storedLoopMove .returnFinal table.reverse waiting
  have mark := storedLoopOne (storedLoopSeal {waiting with answer := table})
  have record := storedLoopMove .returnHistory history.reverse {answer := storedLoopMark::table,fixed := fixed.reverse,fuel := B}
  have clearFuel := storedLoopMove .clearFuel B {answer := history++storedLoopMark::table,fixed := fixed.reverse}
  have clearFixed := storedLoopMove .clearFixed fixed.reverse {answer := history++storedLoopMark::table}
  simp only [storedLoopSource,storedLoopAfter,storedLoopDestination,storedLoopPut,storedLoopGet,storedLoopPrepend,
    waiting,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park restore record clearFuel clearFixed
  have first := storedLoopThen (storedLoopThen park restore) mark
  have last := storedLoopThen (storedLoopThen record clearFuel) clearFixed
  rw [storedLoopHalt]
  apply storedLoopWithin (storedLoopThen first last)
  simp only [B,List.length_replicate]
  omega

private theorem storedLoopPrefixLength {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply : ℕ) :
    (storedLoopPrefix arcs free ceiling source target supply).length =
      (encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling [] source target supply).length+1 := by
  let F := encodeSteinerUnaryWeightedStoredSeparator arcs free ceiling [] source target supply
  change (storedLoopWrap (F.map Sum.inr++[Sum.inl ()])).length = F.length+1
  simp only [storedLoopWrap,List.length_append,List.length_singleton,List.length_map]

private theorem storedLoopRecordLength {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) (cut : List (Fin n × Fin n))
    (found : steinerWeightedSeparatorRows arcs free ceiling rows source target supply = some cut) :
    (storedLoopCutRecord cut).length ≤ (storedLoopPrefix arcs free ceiling source target supply).length+1 := by
  have shape := steinerUnaryWeightedStoredSeparatorAnswer_cut arcs free ceiling rows source target supply
  have cutFits := steinerUnaryWeightedStoredSeparatorAnswer_length_le arcs free ceiling rows source target supply
  rw [shape,found] at cutFits
  simp only [List.length_cons,List.length_map] at cutFits
  have original := steinerUnaryWeightedStoredSeparator_fixed_length arcs free ceiling source target supply
  have prefixSize := storedLoopPrefixLength arcs free ceiling source target supply
  change ((storedLoopWrap (steinerUnaryWeightedStoredStepReport cut))++[storedLoopMark]).length ≤ _
  simp only [storedLoopWrap,List.length_append,List.length_singleton,List.length_map]
  change ((encodeSteinerUnaryCutRowStream cut).map (Sum.inr ∘ Sum.inr ∘ Sum.inr)).length+1+1 ≤ _
  simp only [List.length_map]
  omega

private theorem storedLoopHistoryLength {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply fuel : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    ((steinerWeightedStoredLoopRows arcs free ceiling source target supply fuel rows).2.flatMap storedLoopCutRecord).length ≤
      fuel*((storedLoopPrefix arcs free ceiling source target supply).length+1) := by
  induction fuel generalizing rows with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    unfold steinerWeightedStoredLoopRows
    cases found : steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
    | none => exact Nat.zero_le _
    | some cut =>
      let limit := (storedLoopPrefix arcs free ceiling source target supply).length+1
      let next := steinerChargeWeightedStateRows cut rows
      let tail := (steinerWeightedStoredLoopRows arcs free ceiling source target supply fuel next).2.flatMap storedLoopCutRecord
      have first : (storedLoopCutRecord cut).length ≤ limit := storedLoopRecordLength arcs free ceiling source target supply rows cut found
      have rest : tail.length ≤ fuel*limit := ih next
      change (storedLoopCutRecord cut++tail).length ≤ (fuel+1)*limit
      rw [List.length_append,Nat.succ_mul]
      omega

private theorem storedLoopClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b le
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

private noncomputable def storedLoopRound {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply fuel : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) (history : List StoredLoopSymbol)
    (Y : ℕ) (fits : (encodeSteinerUnaryWeightedStoredStep arcs free ceiling rows source target supply).length ≤ Y) :
    let F := storedLoopPrefix arcs free ceiling source target supply
    let T := storedLoopWrap (steinerUnaryWeightedStoredStepTable rows)
    let B := List.replicate fuel storedLoopTally
    let start := storedLoopCfg (some .fuel) {table := T,fixed := F.reverse,fuel := storedLoopTally::B,history := history}
    let finish := match steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
      | none => storedLoopCfg (some (.move .parkFinal)) {table := T,fixed := F.reverse,fuel := B,history := history}
      | some cut => storedLoopCfg (some .fuel) {
          table := storedLoopWrap (steinerUnaryWeightedStoredStepTable (steinerChargeWeightedStateRows cut rows))
          fixed := F.reverse
          fuel := B
          history := (storedLoopCutRecord cut).reverse++history }
    StoredLoopRun start finish (steinerUnaryWeightedStoredStepMachine_polytime.time.eval Y+8*Y+16) := by
  let F := storedLoopPrefix arcs free ceiling source target supply
  let T := storedLoopWrap (steinerUnaryWeightedStoredStepTable rows)
  let I := encodeSteinerUnaryWeightedStoredStep arcs free ceiling rows source target supply
  let O := steinerUnaryWeightedStoredStepAnswer arcs free ceiling rows source target supply
  let B := List.replicate fuel storedLoopTally
  let p := steinerUnaryWeightedStoredStepMachine_polytime.time
  have shape : storedLoopWrap I = F++T := by
    change storedLoopWrap (encodeSteinerUnaryWeightedStoredStep arcs free ceiling rows source target supply) = _
    rw [encodeSteinerUnaryWeightedStoredStep_append]
    simp only [F,T,storedLoopPrefix,storedLoopWrap,List.map_append]
  have bytes : I.length = F.length+T.length := by
    simpa only [storedLoopWrap,List.length_map,List.length_append] using congrArg List.length shape
  have output : (storedLoopWrap O).length ≤ 2*I.length := by
    simpa only [storedLoopWrap,List.length_map,I,O] using steinerUnaryWeightedStoredStepAnswer_length_le arcs free ceiling rows source target supply
  have child : TM2OutputsInTime StoredLoopChild I (some O) (p.eval I.length) := by
    have exact := steinerUnaryWeightedStoredStepMachine_polytime.outputsFun ⟨n,arcs,free,ceiling,rows,source,target,supply⟩
    change TM2OutputsInTime StoredLoopChild (I.map id) (some (O.map id)) (p.eval I.length) at exact
    simpa only [List.map_id] using exact
  have beginRound := storedLoopCall fuel F T history
  have execute := storedLoopRunChild B F.reverse history child
  rw [shape] at execute
  have ran := storedLoopThen beginRound execute
  have clock : p.eval I.length ≤ p.eval Y := storedLoopClockMono p fits
  change I.length ≤ Y at fits
  dsimp only
  cases found : steinerWeightedSeparatorRows arcs free ceiling rows source target supply with
  | none =>
    have reply : storedLoopWrap O = storedLoopReportBoundary::T := by
      change storedLoopWrap (steinerUnaryWeightedStoredStepAnswer arcs free ceiling rows source target supply) = _
      rw [steinerUnaryWeightedStoredStepAnswer_components,found]
      rfl
    rw [reply] at ran
    have run := storedLoopThen ran (storedLoopCovered T B F.reverse history)
    apply storedLoopWithin run
    change 2*F.length+2*T.length+5+p.eval I.length+(2*T.length+3) ≤ p.eval Y+8*Y+16
    omega
  | some cut =>
    let R := storedLoopWrap (steinerUnaryWeightedStoredStepReport cut)
    let U := storedLoopWrap (steinerUnaryWeightedStoredStepTable (steinerChargeWeightedStateRows cut rows))
    have reply : storedLoopWrap O = R++storedLoopReportBoundary::U := by
      change storedLoopWrap (steinerUnaryWeightedStoredStepAnswer arcs free ceiling rows source target supply) = _
      rw [steinerUnaryWeightedStoredStepAnswer_components,found]
      simp only [storedLoopWrap,R,U,storedLoopReportBoundary,List.map_append,List.map_cons]
    rw [reply] at ran output
    simp only [List.length_append,List.length_cons] at output
    have run := storedLoopThen ran (storedLoopReported cut U B F.reverse history)
    apply storedLoopWithin run
    change 2*F.length+2*T.length+5+p.eval I.length+(R.length+2*U.length+3) ≤ p.eval Y+8*Y+16
    omega

private theorem storedLoopTableLength {n : ℕ} (cuts : List (List (Fin n × Fin n)))
    (initial : List (BinaryWeightedPairRow (Fin n))) (X : ℕ) (input : (encodeSteinerUnaryWeightedStateTable initial).length ≤ X)
    (fuel : cuts.length ≤ X) :
    (storedLoopWrap (steinerUnaryWeightedStoredStepTable (cuts.foldl (fun table cut => steinerChargeWeightedStateRows cut table) initial))).length ≤
      steinerUnaryWeightedStoredTableGrowth X := by
  simpa only [storedLoopWrap,steinerUnaryWeightedStoredStepTable,List.length_map] using
    steinerUnaryWeightedStateTable_fold_length_le cuts initial X input fuel

private noncomputable def storedLoopRunFrom {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply : ℕ) (initial : List (BinaryWeightedPairRow (Fin n))) (X : ℕ)
    (initialFits : (encodeSteinerUnaryWeightedStateTable initial).length ≤ X)
    (fixedFits : (storedLoopPrefix arcs free ceiling source target supply).length ≤ X)
    (fuel : ℕ) (prior : List (List (Fin n × Fin n))) (history : List StoredLoopSymbol) (remainingFits : prior.length+fuel ≤ X) :
    let current := prior.foldl (fun table cut => steinerChargeWeightedStateRows cut table) initial
    let out := steinerWeightedStoredLoopRows arcs free ceiling source target supply fuel current
    let F := (storedLoopPrefix arcs free ceiling source target supply).reverse
    let Y := X+steinerUnaryWeightedStoredTableGrowth X
    Σ remaining : {left : ℕ // left ≤ fuel},
      StoredLoopRun (storedLoopCfg (some .fuel) {
          table := storedLoopWrap (steinerUnaryWeightedStoredStepTable current)
          fuel := List.replicate fuel storedLoopTally
          fixed := F
          history := history })
        (storedLoopCfg (some (.move .parkFinal)) {
          table := storedLoopWrap (steinerUnaryWeightedStoredStepTable out.1)
          fuel := List.replicate remaining.val storedLoopTally
          fixed := F
          history := (out.2.flatMap storedLoopCutRecord).reverse++history })
        (fuel*(steinerUnaryWeightedStoredStepMachine_polytime.time.eval Y+8*Y+16)+1) := by
  induction fuel generalizing prior history with
  | zero =>
    let current := prior.foldl (fun table cut => steinerChargeWeightedStateRows cut table) initial
    let F := (storedLoopPrefix arcs free ceiling source target supply).reverse
    have done := storedLoopOne (storedLoopFuelEmpty {
      table := storedLoopWrap (steinerUnaryWeightedStoredStepTable current),fixed := F,history := history})
    dsimp only
    refine ⟨⟨0,le_rfl⟩,?_⟩
    simpa only [steinerWeightedStoredLoopRows,List.replicate_zero,List.flatMap_nil,List.reverse_nil,List.nil_append,Nat.zero_mul,Nat.zero_add]
      using done
  | succ fuel ih =>
    let current := prior.foldl (fun table cut => steinerChargeWeightedStateRows cut table) initial
    let Y := X+steinerUnaryWeightedStoredTableGrowth X
    let allowance := steinerUnaryWeightedStoredStepMachine_polytime.time.eval Y+8*Y+16
    have stored := storedLoopTableLength prior initial X initialFits (by omega)
    have queryFits : (encodeSteinerUnaryWeightedStoredStep arcs free ceiling current source target supply).length ≤ Y := by
      have framework := Nat.add_le_add fixedFits stored
      rw [encodeSteinerUnaryWeightedStoredStep_append,List.length_append]
      simpa only [storedLoopPrefix,storedLoopWrap,List.length_map,current,Y] using framework
    have round := storedLoopRound arcs free ceiling source target supply fuel current history Y queryFits
    dsimp only at round ⊢
    cases found : steinerWeightedSeparatorRows arcs free ceiling current source target supply with
    | none =>
      rw [found] at round
      refine ⟨⟨fuel,Nat.le_succ _⟩,?_⟩
      have decision : steinerWeightedSeparatorRows arcs free ceiling
          (prior.foldl (fun table cut => steinerChargeWeightedStateRows cut table) initial) source target supply = none := found
      simp only [steinerWeightedStoredLoopRows,decision,List.flatMap_nil,List.reverse_nil,List.nil_append]
      apply storedLoopWithin round
      change allowance ≤ (fuel+1)*allowance+1
      rw [Nat.succ_mul]
      omega
    | some cut =>
      let next := steinerChargeWeightedStateRows cut current
      let past := prior++[cut]
      have extension : past.length+fuel ≤ X := by
        simp only [past,List.length_append,List.length_singleton]
        omega
      have nextRows : past.foldl (fun table cut => steinerChargeWeightedStateRows cut table) initial = next := by
        simp only [past,next,current,List.foldl_append,List.foldl_cons,List.foldl_nil]
      obtain ⟨remaining,future⟩ := ih past ((storedLoopCutRecord cut).reverse++history) extension
      dsimp only at future
      rw [nextRows] at future
      rw [found] at round
      have run := storedLoopThen round future
      refine ⟨⟨remaining.val,remaining.property.trans (Nat.le_succ _)⟩,?_⟩
      have decision : steinerWeightedSeparatorRows arcs free ceiling
          (prior.foldl (fun table cut => steinerChargeWeightedStateRows cut table) initial) source target supply = some cut := found
      simp only [steinerWeightedStoredLoopRows,decision,List.flatMap_cons,List.reverse_append,List.append_assoc]
      apply storedLoopWithin run
      change allowance+(fuel*allowance+1) ≤ (fuel+1)*allowance+1
      rw [Nat.succ_mul]
      omega

private theorem storedLoopResultLengths {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply fuel : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) (X : ℕ)
    (initialFits : (encodeSteinerUnaryWeightedStateTable rows).length ≤ X)
    (fixedFits : (storedLoopPrefix arcs free ceiling source target supply).length ≤ X) (fuelFits : fuel ≤ X) :
    let out := steinerWeightedStoredLoopRows arcs free ceiling source target supply fuel rows
    (storedLoopWrap (steinerUnaryWeightedStoredStepTable out.1)).length ≤ steinerUnaryWeightedStoredTableGrowth X ∧
    (out.2.flatMap storedLoopCutRecord).length ≤ X*(X+1) := by
  let out := steinerWeightedStoredLoopRows arcs free ceiling source target supply fuel rows
  have table : out.1 = out.2.foldl (fun table cut => steinerChargeWeightedStateRows cut table) rows :=
    steinerWeightedStoredLoopRows_table arcs free ceiling source target supply fuel rows
  have count : out.2.length ≤ fuel := steinerWeightedStoredLoopRows_count arcs free ceiling source target supply fuel rows
  have history := storedLoopHistoryLength arcs free ceiling source target supply fuel rows
  refine ⟨?_,history.trans (Nat.mul_le_mul fuelFits (Nat.add_le_add_right fixedFits 1))⟩
  change (storedLoopWrap (steinerUnaryWeightedStoredStepTable out.1)).length ≤ _
  rw [table]
  exact storedLoopTableLength out.2 rows X initialFits (count.trans fuelFits)

/-- The report archive is quadratic in the input length, and the final stored table has the cubic growth bound. -/
theorem steinerUnaryWeightedStoredLoopAnswer_length_le {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply fuel : ℕ) :
    let X := (encodeSteinerUnaryWeightedStoredLoop arcs free ceiling rows source target supply fuel).length
    (steinerUnaryWeightedStoredLoopAnswer arcs free ceiling rows source target supply fuel).length ≤
      steinerUnaryWeightedStoredTableGrowth X+X*(X+1)+1 := by
  let F := storedLoopPrefix arcs free ceiling source target supply
  let T := (encodeSteinerUnaryWeightedStateTable rows).length
  let X := (encodeSteinerUnaryWeightedStoredLoop arcs free ceiling rows source target supply fuel).length
  have size : X = fuel+F.length+T+2 := by
    simp only [X,encodeSteinerUnaryWeightedStoredLoop,List.length_replicate,List.length_append,List.length_cons,T,F,storedLoopWrap,
      steinerUnaryWeightedStoredStepTable,List.length_map]
    omega
  obtain ⟨table,history⟩ := storedLoopResultLengths arcs free ceiling source target supply fuel rows X
    (by change T ≤ X; omega) (by change F.length ≤ X; omega) (by omega)
  dsimp only
  simp only [steinerUnaryWeightedStoredLoopAnswer,List.length_append,List.length_cons]
  change _ ≤ steinerUnaryWeightedStoredTableGrowth X+X*(X+1)+1
  omega

/-- The loop composes the weighted round clock with the bound on any intermediate frame. -/
noncomputable def steinerUnaryWeightedStoredLoopTime (size : ℕ) : ℕ :=
  let stage := size+steinerUnaryWeightedStoredTableGrowth size
  size*(steinerUnaryWeightedStoredStepMachine_polytime.time.eval stage+8*stage+16)+
    2*stage+size*(size+1)+3*size+10

/-- Repeat the native weighted round with a uniform clock and return its exact chronological reports and final table. -/
noncomputable def steinerUnaryWeightedStoredLoopMachine_run {n : ℕ} (arcs free : List (Fin n × Fin n))
    (ceiling : List Bool) (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply fuel : ℕ) :
    let input := encodeSteinerUnaryWeightedStoredLoop arcs free ceiling rows source target supply fuel
    TM2OutputsInTime steinerUnaryWeightedStoredLoopMachine input
      (some (steinerUnaryWeightedStoredLoopAnswer arcs free ceiling rows source target supply fuel))
      (steinerUnaryWeightedStoredLoopTime input.length) := by
  let raw := encodeSteinerUnaryWeightedStoredStep arcs free ceiling [] source target supply
  let F := storedLoopPrefix arcs free ceiling source target supply
  let S := storedLoopWrap (steinerUnaryWeightedStoredStepTable rows)
  let X := (encodeSteinerUnaryWeightedStoredLoop arcs free ceiling rows source target supply fuel).length
  let Y := X+steinerUnaryWeightedStoredTableGrowth X
  let allowance := steinerUnaryWeightedStoredStepMachine_polytime.time.eval Y+8*Y+16
  let out := steinerWeightedStoredLoopRows arcs free ceiling source target supply fuel rows
  let H := out.2.flatMap storedLoopCutRecord
  let T := storedLoopWrap (steinerUnaryWeightedStoredStepTable out.1)
  have size : X = fuel+F.length+S.length+2 := by
    change (List.replicate fuel storedLoopTally++storedLoopMark::(F++storedLoopMark::S)).length = _
    simp only [List.length_replicate,List.length_append,List.length_cons]
    omega
  have initial : (encodeSteinerUnaryWeightedStateTable rows).length ≤ X := by
    have symbols : S.length = (encodeSteinerUnaryWeightedStateTable rows).length := by
      simp only [S,storedLoopWrap,steinerUnaryWeightedStoredStepTable,List.length_map]
    omega
  have fixedFits : F.length ≤ X := by omega
  have fuelFits : fuel ≤ X := by omega
  have start := storedLoopPrepare fuel raw S
  let rounds := storedLoopRunFrom arcs free ceiling source target supply rows X initial fixedFits fuel [] [] (by simpa only [List.length_nil,Nat.zero_add] using fuelFits)
  have scanned := rounds.2
  dsimp only at scanned
  simp only [List.foldl_nil,List.append_nil] at scanned
  have finish := storedLoopFinish T H F rounds.1.val
  have run := storedLoopThen (storedLoopThen start scanned) finish
  have calls := Nat.mul_le_mul_right allowance fuelFits
  have left : rounds.1.val ≤ X := rounds.1.property.trans fuelFits
  obtain ⟨table,history⟩ := storedLoopResultLengths arcs free ceiling source target supply fuel rows X initial fixedFits fuelFits
  change T.length ≤ steinerUnaryWeightedStoredTableGrowth X at table
  change H.length ≤ X*(X+1) at history
  dsimp only
  apply storedLoopWithin run
  change fuel+F.length+2+(fuel*allowance+1)+(2*T.length+H.length+F.length+rounds.1.val+6) ≤
    X*allowance+2*Y+X*(X+1)+3*X+10
  omega

/-- A supplied unary round budget and compact weighted request give a uniform native polynomial bound. -/
noncomputable def steinerUnaryWeightedStoredLoopMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List Bool × List (BinaryWeightedPairRow (Fin n)) ×
          Fin n × Fin n × ℕ × ℕ =>
        match request with
        | ⟨_,arcs,free,ceiling,rows,source,target,supply,fuel⟩ =>
          encodeSteinerUnaryWeightedStoredLoop arcs free ceiling rows source target supply fuel)
      id (fun request => match request with
        | ⟨_,arcs,free,ceiling,rows,source,target,supply,fuel⟩ =>
          steinerUnaryWeightedStoredLoopAnswer arcs free ceiling rows source target supply fuel) where
  tm := steinerUnaryWeightedStoredLoopMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let Y := X+X*(X*(Polynomial.C 2*X+Polynomial.C 1)+Polynomial.C 7*X+Polynomial.C 6)
    X*(steinerUnaryWeightedStoredStepMachine_polytime.time.comp Y+Polynomial.C 8*Y+Polynomial.C 16)+
      Polynomial.C 2*Y+X*(X+Polynomial.C 1)+Polynomial.C 3*X+Polynomial.C 10
  outputsFun request := by
    rcases request with ⟨n,arcs,free,ceiling,rows,source,target,supply,fuel⟩
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,steinerUnaryWeightedStoredLoopTime,steinerUnaryWeightedStoredTableGrowth] using
      steinerUnaryWeightedStoredLoopMachine_run arcs free ceiling rows source target supply fuel

end OnlineReachabilityPreservers
