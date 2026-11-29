import OnlineReachabilityPreservers.SteinerUnaryIntervalRowsMachine
import OnlineReachabilityPreservers.SteinerUnaryThinPreparedSeparatorMachine

/-! A thin cut from the original graph computes the interval before building the separator input. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Compute the exact original ordered interval, then run the prepared thin cut. -/
def steinerThinCutRows {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) : Option (List (Fin n × Fin n)) :=
  steinerThinPreparedSeparatorRows (steinerIntervalArcRows rows demand) keys cells ceiling demand.1 demand.2 supply

/-- The exact optional ordered cut agrees with the full metered cut on the original graph. -/
theorem steinerThinCutRows_binary {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (base ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) (code : Fin n → List Bool) (width : ℕ)
    (size : binaryWordValue base = n) (numeric : ∀ vertex, binaryWordValue (code vertex) = vertex.val)
    (bounded : ∀ vertex, (code vertex).length ≤ width) :
    (binaryThinCutWithWork (binaryEncodeArcs code rows) (binaryEncodeArcs code keys) base ceiling cells
      (code demand.1) (code demand.2) n supply).1 =
      (steinerThinCutRows rows keys cells ceiling demand supply).map (binaryEncodeArcs code) := by
  have injective : Function.Injective code := fun a b equal =>
    Fin.ext ((numeric a).symm.trans ((congrArg binaryWordValue equal).trans (numeric b)))
  unfold binaryThinCutWithWork
  dsimp only
  rw [steinerIntervalArcRows_binary rows demand code injective width bounded]
  exact steinerThinPreparedSeparatorRows_binary _ keys cells base ceiling demand.1 demand.2 supply code width size numeric bounded

/-- The original graph and decoded load table give the outgoing arcs of the reference violation side. -/
theorem steinerThinCutRows_refines {n width : ℕ} (rows keys : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (table : FinThinLoadTable n) (cells : List (List Bool)) (ceiling : List Bool)
    (complete : ∀ edge, edge ∈ keys) (ceilingValue : binaryWordValue ceiling = rows.toFinset.card)
    (encoded : EncodesThinLoadTable table cells width) :
    let out := steinerThinCutRows rows keys cells ceiling demand rows.toFinset.card
    match fastThinViolation rows.toFinset demand table.read with
    | none => out = none
    | some side => ∃ cut : List (Fin n × Fin n), out = some cut ∧
        cut.toFinset = outgoingCut (intervalArcs rows.toFinset demand) side ∧ (rows.Nodup → cut.Nodup) := by
  let active := steinerIntervalArcRows rows demand
  have agrees := steinerThinPreparedSeparatorRows_refines rows.toFinset demand table active keys cells ceiling
    (steinerIntervalArcRows_toFinset rows demand) complete ceilingValue encoded
  dsimp only at agrees ⊢
  cases answer : fastThinViolation rows.toFinset demand table.read with
  | none =>
    rw [answer] at agrees
    exact agrees
  | some side =>
    rw [answer] at agrees
    obtain ⟨cut,result,eqSet,simple⟩ := agrees
    exact ⟨cut,result,eqSet,fun noRepeats => simple (noRepeats.filter _)⟩

private abbrev ThinCutSymbol := SteinerGraphSeedStartSymbol
private def thinCutTally : ThinCutSymbol := steinerGraphSeedWordSymbol (some true)
private def thinCutFalse : ThinCutSymbol := steinerGraphSeedWordSymbol (some false)
private def thinCutEnd : ThinCutSymbol := steinerGraphSeedWordSymbol none
private def thinCutMark : ThinCutSymbol := Sum.inl ()
private def thinCutDivider : ThinCutSymbol := Sum.inr (Sum.inl true)
private def thinCutKey (value : ℕ) : List ThinCutSymbol := List.replicate value thinCutTally++[thinCutEnd]

private def thinCutMiddle {n : ℕ} (keys : List (Fin n × Fin n)) (target : Fin n) (supply : ℕ) : List ThinCutSymbol :=
  thinCutMark::(thinCutKey supply++(thinCutKey target.val++steinerGraphSeedEarlyDivider::
    (encodeSteinerUnaryResidualGraph (n := n) []++(encodeSteinerUnaryCutRowStream keys++[thinCutMark]))))

private def thinCutTail (n : ℕ) (cells : List (List Bool)) (ceiling : List Bool) : List ThinCutSymbol :=
  thinCutMark::(List.replicate n thinCutTally++thinCutFalse::((encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol++
    thinCutMark::ceiling.map (steinerGraphSeedWordSymbol ∘ some)))

/-- Three separator fields are followed by the original interval query. -/
def encodeSteinerUnaryThinCut {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) : List ThinCutSymbol :=
  thinCutKey demand.1.val++thinCutDivider::(thinCutMiddle keys demand.2 supply++thinCutDivider::
    (thinCutTail n cells ceiling++thinCutDivider::encodeSteinerUnaryIntervalRows rows demand))

/-- Report the prepared separator's result on the computed interval. -/
def steinerUnaryThinCutAnswer {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) : List ThinCutSymbol :=
  steinerUnaryThinPreparedSeparatorAnswer (steinerIntervalArcRows rows demand) keys cells ceiling demand.1 demand.2 supply

theorem steinerUnaryThinCutAnswer_rows {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) :
    steinerUnaryThinCutAnswer rows keys cells ceiling demand supply =
      match steinerThinCutRows rows keys cells ceiling demand supply with
      | none => []
      | some cut => thinCutMark::encodeSteinerUnaryCutRowStream cut :=
  steinerUnaryThinPreparedSeparatorAnswer_rows _ keys cells ceiling demand.1 demand.2 supply

private theorem thinCutHandoff {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) :
    encodeSteinerUnaryThinPreparedSeparator active keys cells ceiling demand.1 demand.2 supply =
      thinCutKey demand.1.val++(encodeSteinerUnaryCutRowStream active++(thinCutMiddle keys demand.2 supply++
        (encodeSteinerUnaryCutRowStream active++thinCutTail n cells ceiling))) := by
  unfold encodeSteinerUnaryThinPreparedSeparator encodeSteinerUnaryThinCapacityTable encodeSteinerUnaryThinCapacityShared
  change (thinCutKey demand.1.val++(encodeSteinerUnaryCutRowStream active++thinCutMark::
    (thinCutKey supply++thinCutKey demand.2.val)))++steinerGraphSeedEarlyDivider::
      (encodeSteinerUnaryResidualGraph (n := n) []++(encodeSteinerUnaryCutRowStream keys++thinCutMark::
        (encodeSteinerUnaryCutRowStream active++thinCutTail n cells ceiling))) = _
  simp only [thinCutMiddle,List.append_assoc,List.cons_append,List.nil_append]

private theorem thinCutKeySafe (value : ℕ) : thinCutDivider ∉ thinCutKey value := by
  simp [thinCutKey,thinCutDivider,thinCutTally,thinCutEnd,steinerGraphSeedWordSymbol]

private theorem thinCutMiddleSafe {n : ℕ} (keys : List (Fin n × Fin n)) (target : Fin n) (supply : ℕ) :
    thinCutDivider ∉ thinCutMiddle keys target supply := by
  have header : encodeSteinerUnaryResidualGraph (n := n) [] = thinCutKey n := by
    change thinCutKey n++[] = thinCutKey n
    exact List.append_nil _
  simp [thinCutMiddle,header,thinCutKey,thinCutTally,thinCutEnd,thinCutMark,thinCutDivider,steinerGraphSeedEarlyDivider,
    encodeSteinerUnaryCutRowStream,List.mem_map,steinerGraphSeedWordSymbol]

private theorem thinCutTailSafe (n : ℕ) (cells : List (List Bool)) (ceiling : List Bool) : thinCutDivider ∉ thinCutTail n cells ceiling := by
  simp [thinCutTail,thinCutDivider,thinCutMark,thinCutTally,thinCutFalse,List.mem_map,steinerGraphSeedWordSymbol]

private abbrev ThinCutInterval := steinerUnaryIntervalRowsMachine
private abbrev ThinCutSeparator := steinerUnaryThinPreparedSeparatorMachine
private instance : Fintype ThinCutInterval.Λ := ThinCutInterval.ΛFin
private instance : Fintype ThinCutInterval.σ := ThinCutInterval.σFin
private instance : Fintype ThinCutSeparator.Λ := ThinCutSeparator.ΛFin
private instance : Fintype ThinCutSeparator.σ := ThinCutSeparator.σFin

private inductive ThinCutPart where
  | before | between | after
  deriving DecidableEq

private instance : Fintype ThinCutPart where
  elems := {.before,.between,.after}
  complete := by intro part; cases part <;> simp

private inductive ThinCutMove where
  | archiveActive | feedTail | feedSecondActive | feedMiddle | feedFirstActive | feedBefore
  deriving DecidableEq

private instance : Fintype ThinCutMove where
  elems := {.archiveActive,.feedTail,.feedSecondActive,.feedMiddle,.feedFirstActive,.feedBefore}
  complete := by intro part; cases part <;> simp

private inductive ThinCutLabel where
  | field (part : ThinCutPart) | move (part : ThinCutMove) | finish
  | interval (label : ThinCutInterval.Λ) | separate (label : ThinCutSeparator.Λ)
  deriving Fintype

private inductive ThinCutPort where
  | input | separator | active | before | between | after | firstActive | secondActive
  deriving DecidableEq

private def thinCutSlot : ThinCutPort → Fin 55
  | .input => 5
  | .separator => 0
  | .active => 45
  | .before => 50
  | .between => 51
  | .after => 52
  | .firstActive => 53
  | .secondActive => 54

private abbrev ThinCutRegister := Option ThinCutSymbol × ThinCutInterval.σ × ThinCutSeparator.σ
private abbrev ThinCutCode := StackMachineTag.Program (Fin 55) ThinCutSymbol ThinCutLabel ThinCutRegister

private def thinCutInitial : ThinCutRegister := (none,ThinCutInterval.initialState,ThinCutSeparator.initialState)
private def thinCutNext (label : ThinCutLabel) : ThinCutCode := load (fun _ => thinCutInitial) (goto fun _ => label)
private def thinCutStop : ThinCutCode := load (fun _ => thinCutInitial) halt
private def thinCutPop (port : ThinCutPort) (rest : ThinCutCode) : ThinCutCode :=
  pop (thinCutSlot port) (fun _ word => (word,ThinCutInterval.initialState,ThinCutSeparator.initialState)) rest
private def thinCutKeep (ports : List ThinCutPort) (rest : ThinCutCode) : ThinCutCode :=
  ports.foldr (fun port code => push (thinCutSlot port) (fun r => r.1.getD thinCutDivider) code) rest

private def thinCutIntervalStart : ThinCutLabel := .interval ThinCutInterval.main
private def thinCutSeparatorStart : ThinCutLabel := .separate ThinCutSeparator.main

private def thinCutFieldPort : ThinCutPart → ThinCutPort
  | .before => .before
  | .between => .between
  | .after => .after

private def thinCutFieldAfter : ThinCutPart → ThinCutLabel
  | .before => .field .between
  | .between => .field .after
  | .after => thinCutIntervalStart

private def thinCutMoveSource : ThinCutMove → ThinCutPort
  | .archiveActive => .active
  | .feedTail => .after
  | .feedSecondActive => .secondActive
  | .feedMiddle => .between
  | .feedFirstActive => .firstActive
  | .feedBefore => .before

private def thinCutMoveDestination : ThinCutMove → List ThinCutPort
  | .archiveActive => [.firstActive,.secondActive]
  | _ => [.separator]

private def thinCutMoveAfter : ThinCutMove → Option ThinCutLabel
  | .archiveActive => some (.move .feedTail)
  | .feedTail => some (.move .feedSecondActive)
  | .feedSecondActive => some (.move .feedMiddle)
  | .feedMiddle => some (.move .feedFirstActive)
  | .feedFirstActive => some (.move .feedBefore)
  | .feedBefore => some thinCutSeparatorStart

private def thinCutIntervalTag :
    StackMachineTag ThinCutSymbol ThinCutSymbol ThinCutInterval.Λ ThinCutLabel ThinCutInterval.σ ThinCutRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,ThinCutSeparator.initialState)
  readRegister r := r.2.1
  writeLabel := .interval
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinCutSeparatorTag :
    StackMachineTag ThinCutSymbol ThinCutSymbol ThinCutSeparator.Λ ThinCutLabel ThinCutSeparator.σ ThinCutRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,ThinCutInterval.initialState,r)
  readRegister r := r.2.2
  writeLabel := .separate
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinCutSlots {k : ℕ} (upper : k ≤ 50) : Fin k ↪ Fin 55 where
  toFun i := ⟨i.val,(i.isLt.trans_le upper).trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 55 → ℕ) same)

private def thinCutIntervalSlots : Fin 46 ↪ Fin 55 := thinCutSlots (by decide)
private def thinCutSeparatorSlots : Fin 50 ↪ Fin 55 := thinCutSlots (by decide)

private def thinCutIntervalCode : ThinCutLabel →
    StackMachineTag.Program (Fin 46) ThinCutSymbol ThinCutLabel ThinCutRegister
  | .interval label => thinCutIntervalTag.returningStatement (.move .archiveActive) (ThinCutInterval.m label)
  | _ => halt

private def thinCutSeparatorCode : ThinCutLabel →
    StackMachineTag.Program (Fin 50) ThinCutSymbol ThinCutLabel ThinCutRegister
  | .separate label => thinCutSeparatorTag.returningStatement .finish (ThinCutSeparator.m label)
  | _ => halt

private def thinCutProgram : ThinCutLabel → ThinCutCode
  | .field part => thinCutPop .input <|
      branch (fun r => decide (r.1 = some thinCutDivider)) (thinCutNext (thinCutFieldAfter part))
        (thinCutKeep [thinCutFieldPort part] (thinCutNext (.field part)))
  | .move part => thinCutPop (thinCutMoveSource part) <|
      branch (fun r => r.1.isSome) (thinCutKeep (thinCutMoveDestination part) (thinCutNext (.move part)))
        ((thinCutMoveAfter part).elim thinCutStop thinCutNext)
  | .interval label => StackIndexEmbedding.statement thinCutIntervalSlots (thinCutIntervalCode (.interval label))
  | .separate label => StackIndexEmbedding.statement thinCutSeparatorSlots (thinCutSeparatorCode (.separate label))
  | .finish => thinCutStop

/-- The native interval output is copied into both places in the exact separator frame. -/
abbrev steinerUnaryThinCutMachine : FinTM2 where
  K := Fin 55
  k₀ := 5
  k₁ := 0
  Γ _ := ThinCutSymbol
  Λ := ThinCutLabel
  main := .field .before
  σ := ThinCutRegister
  initialState := thinCutInitial
  m := thinCutProgram

@[ext]
private structure ThinCutWords where
  input : List ThinCutSymbol := []
  separator : List ThinCutSymbol := []
  active : List ThinCutSymbol := []
  before : List ThinCutSymbol := []
  between : List ThinCutSymbol := []
  after : List ThinCutSymbol := []
  firstActive : List ThinCutSymbol := []
  secondActive : List ThinCutSymbol := []

private def thinCutGet (words : ThinCutWords) : ThinCutPort → List ThinCutSymbol
  | .input => words.input
  | .separator => words.separator
  | .active => words.active
  | .before => words.before
  | .between => words.between
  | .after => words.after
  | .firstActive => words.firstActive
  | .secondActive => words.secondActive

private def thinCutPut (words : ThinCutWords) (port : ThinCutPort) (word : List ThinCutSymbol) : ThinCutWords :=
  match port with
  | .input => {words with input := word}
  | .separator => {words with separator := word}
  | .active => {words with active := word}
  | .before => {words with before := word}
  | .between => {words with between := word}
  | .after => {words with after := word}
  | .firstActive => {words with firstActive := word}
  | .secondActive => {words with secondActive := word}

private def thinCutTapes (words : ThinCutWords) (i : Fin 55) : List ThinCutSymbol :=
  if i = 5 then words.input else if i = 0 then words.separator else if i = 45 then words.active
  else if i = 50 then words.before else if i = 51 then words.between else if i = 52 then words.after
  else if i = 53 then words.firstActive else if i = 54 then words.secondActive else []

private def thinCutCfg (label : Option ThinCutLabel) (words : ThinCutWords) : steinerUnaryThinCutMachine.Cfg :=
  ⟨label,thinCutInitial,thinCutTapes words⟩

private abbrev ThinCutRun (a b : steinerUnaryThinCutMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinCutMachine.step a (some b) time

private def thinCutOne {a b : steinerUnaryThinCutMachine.Cfg}
    (step : steinerUnaryThinCutMachine.step a = some b) : ThinCutRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def thinCutThen {a b c : steinerUnaryThinCutMachine.Cfg} {x y : ℕ}
    (first : ThinCutRun a b x) (second : ThinCutRun b c y) : ThinCutRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def thinCutWithin {a b : steinerUnaryThinCutMachine.Cfg} {x y : ℕ}
    (run : ThinCutRun a b x) (fits : x ≤ y) : ThinCutRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem thinCutTapeRead (words : ThinCutWords) (port : ThinCutPort) :
    thinCutTapes words (thinCutSlot port) = thinCutGet words port := by
  cases port <;> rfl

private theorem thinCutTapeWrite (words : ThinCutWords) (port : ThinCutPort) (data : List ThinCutSymbol) :
    Function.update (thinCutTapes words) (thinCutSlot port) data =
      thinCutTapes (thinCutPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem thinCutGetPut (words : ThinCutWords) (port read : ThinCutPort) (data : List ThinCutSymbol) :
    thinCutGet (thinCutPut words port data) read = if read = port then data else thinCutGet words read := by
  cases port <;> cases read <;> rfl

private theorem thinCutPutPut (words : ThinCutWords) (port : ThinCutPort)
    (first second : List ThinCutSymbol) :
    thinCutPut (thinCutPut words port first) port second = thinCutPut words port second := by
  cases port <;> rfl

private theorem thinCutWordsEq {a b : ThinCutWords} (equal : ∀ port, thinCutGet a port = thinCutGet b port) :
    a = b :=
  ThinCutWords.ext (equal .input) (equal .separator) (equal .active) (equal .before) (equal .between)
    (equal .after) (equal .firstActive) (equal .secondActive)

private def thinCutPrepend (ports : List ThinCutPort) (data : List ThinCutSymbol)
    (words : ThinCutWords) : ThinCutWords :=
  ports.foldl (fun ws port => thinCutPut ws port (data++thinCutGet ws port)) words

private theorem thinCutPrependRead (ports : List ThinCutPort) (unique : ports.Nodup)
    (data : List ThinCutSymbol) (words : ThinCutWords) (port : ThinCutPort) :
    thinCutGet (thinCutPrepend ports data words) port =
      if port ∈ ports then data++thinCutGet words port else thinCutGet words port := by
  induction ports generalizing words with
  | nil => simp [thinCutPrepend]
  | cons first rest ih =>
    let next := thinCutPut words first (data++thinCutGet words first)
    have separate := List.nodup_cons.mp unique
    change thinCutGet (thinCutPrepend rest data next) port =
      if port ∈ first::rest then data++thinCutGet words port else thinCutGet words port
    rw [ih separate.2,thinCutGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem thinCutPrependEmpty (ports : List ThinCutPort) (unique : ports.Nodup) (words : ThinCutWords) :
    thinCutPrepend ports [] words = words := by
  apply thinCutWordsEq
  intro port
  simp only [thinCutPrependRead ports unique,List.nil_append,ite_self]

private theorem thinCutPrependAppend (ports : List ThinCutPort) (unique : ports.Nodup)
    (first second : List ThinCutSymbol) (words : ThinCutWords) :
    thinCutPrepend ports first (thinCutPrepend ports second words) = thinCutPrepend ports (first++second) words := by
  apply thinCutWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [thinCutPrependRead ports unique,present,List.append_assoc]

private theorem thinCutPrependWrite (ports : List ThinCutPort) (unique : ports.Nodup)
    (part : ThinCutPort) (apart : part ∉ ports) (prefixWord data : List ThinCutSymbol) (words : ThinCutWords) :
    thinCutPrepend ports prefixWord (thinCutPut words part data) =
      thinCutPut (thinCutPrepend ports prefixWord words) part data := by
  apply thinCutWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [thinCutPrependRead ports unique,thinCutGetPut,apart]
  · simp [thinCutPrependRead ports unique,thinCutGetPut,same]

private theorem thinCutKeepStepAux (ports : List ThinCutPort) (symbol : ThinCutSymbol)
    (rest : ThinCutCode) (words : ThinCutWords) :
    TM2.stepAux (thinCutKeep ports rest)
        (some symbol,ThinCutInterval.initialState,ThinCutSeparator.initialState)
        (thinCutTapes words) =
      TM2.stepAux rest
        (some symbol,ThinCutInterval.initialState,ThinCutSeparator.initialState)
        (thinCutTapes (thinCutPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (thinCutKeep ports rest) _ (Function.update (thinCutTapes words) (thinCutSlot port)
        (symbol::thinCutTapes words (thinCutSlot port))) = _
    rw [thinCutTapeRead,thinCutTapeWrite]
    exact ih _

private theorem thinCutMoveUnique (part : ThinCutMove) : (thinCutMoveDestination part).Nodup := by
  cases part <;> decide +revert

private theorem thinCutMoveApart (part : ThinCutMove) : thinCutMoveSource part ∉ thinCutMoveDestination part := by
  cases part <;> decide +revert

private theorem thinCutMoveOne (part : ThinCutMove) (symbol : ThinCutSymbol) (tail : List ThinCutSymbol)
    (words : ThinCutWords) :
    steinerUnaryThinCutMachine.step
      (thinCutCfg (some (.move part)) (thinCutPut words (thinCutMoveSource part) (symbol::tail))) =
      some (thinCutCfg (some (.move part))
        (thinCutPut (thinCutPrepend (thinCutMoveDestination part) [symbol] words) (thinCutMoveSource part) tail)) := by
  change some (TM2.stepAux (thinCutProgram (.move part)) thinCutInitial
    (thinCutTapes (thinCutPut words (thinCutMoveSource part) (symbol::tail)))) = _
  simp only [thinCutProgram,thinCutPop,TM2.stepAux,thinCutTapeRead,thinCutGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,thinCutTapeWrite,thinCutPutPut]
  rw [thinCutKeepStepAux,thinCutPrependWrite _ (thinCutMoveUnique part) _ (thinCutMoveApart part)]
  rfl

private theorem thinCutMoveLast (part : ThinCutMove) (words : ThinCutWords) :
    steinerUnaryThinCutMachine.step
      (thinCutCfg (some (.move part)) (thinCutPut words (thinCutMoveSource part) [])) =
      some (thinCutCfg (thinCutMoveAfter part) (thinCutPut words (thinCutMoveSource part) [])) := by
  change some (TM2.stepAux (thinCutProgram (.move part)) thinCutInitial
    (thinCutTapes (thinCutPut words (thinCutMoveSource part) []))) = _
  simp only [thinCutProgram,thinCutPop,TM2.stepAux,thinCutTapeRead,thinCutGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,thinCutTapeWrite,thinCutPutPut]
  cases thinCutMoveAfter part <;> rfl

private def thinCutMove (part : ThinCutMove) (word : List ThinCutSymbol) (words : ThinCutWords) :
    ThinCutRun (thinCutCfg (some (.move part)) (thinCutPut words (thinCutMoveSource part) word))
      (thinCutCfg (thinCutMoveAfter part) (thinCutPut
        (thinCutPrepend (thinCutMoveDestination part) word.reverse words) (thinCutMoveSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,thinCutPrependEmpty _ (thinCutMoveUnique part)]
    exact thinCutOne (thinCutMoveLast part words)
  | cons symbol word ih =>
    have first := thinCutOne (thinCutMoveOne part symbol word words)
    have all := thinCutThen first (ih (thinCutPrepend (thinCutMoveDestination part) [symbol] words))
    rw [thinCutPrependAppend _ (thinCutMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem thinCutInit (word : List ThinCutSymbol) :
    initList steinerUnaryThinCutMachine word = thinCutCfg (some (.field .before)) {input := word} := by
  apply congrArg (fun stk : Fin 55 → List ThinCutSymbol =>
    (⟨some (.field .before),thinCutInitial,stk⟩ : steinerUnaryThinCutMachine.Cfg))
  funext i
  simp [steinerUnaryThinCutMachine,thinCutTapes]

private theorem thinCutHalt (word : List ThinCutSymbol) :
    haltList steinerUnaryThinCutMachine word = thinCutCfg none {separator := word} := by
  apply congrArg (fun stk : Fin 55 → List ThinCutSymbol =>
    (⟨none,thinCutInitial,stk⟩ : steinerUnaryThinCutMachine.Cfg))
  funext i
  by_cases zero : i = 0
  · subst i; rfl
  · simp [steinerUnaryThinCutMachine,thinCutTapes,zero]

private theorem thinCutFieldApart (part : ThinCutPart) : ThinCutPort.input ∉ [thinCutFieldPort part] := by
  cases part <;> decide

private theorem thinCutReadSymbol (part : ThinCutPart) (symbol : ThinCutSymbol) (remaining : List ThinCutSymbol)
    (words : ThinCutWords) (different : symbol ≠ thinCutDivider) :
    steinerUnaryThinCutMachine.step (thinCutCfg (some (.field part)) {words with input := symbol::remaining}) =
      some (thinCutCfg (some (.field part))
        (thinCutPut (thinCutPrepend [thinCutFieldPort part] [symbol] words) .input remaining)) := by
  change some (TM2.stepAux (thinCutProgram (.field part)) thinCutInitial (thinCutTapes (thinCutPut words .input (symbol::remaining)))) = _
  simp only [thinCutProgram,thinCutPop,TM2.stepAux,thinCutTapeRead,thinCutGetPut,ite_true,List.head?_cons,List.tail_cons,
    Option.some.injEq,different,decide_false,Bool.cond_false,thinCutTapeWrite,thinCutPutPut]
  rw [thinCutKeepStepAux,thinCutPrependWrite _ (List.nodup_singleton _) _ (thinCutFieldApart part)]
  rfl

private theorem thinCutReadDivider (part : ThinCutPart) (remaining : List ThinCutSymbol) (words : ThinCutWords) :
    steinerUnaryThinCutMachine.step (thinCutCfg (some (.field part)) {words with input := thinCutDivider::remaining}) =
      some (thinCutCfg (some (thinCutFieldAfter part)) {words with input := remaining}) := by
  change some (⟨some (thinCutFieldAfter part),thinCutInitial,Function.update
    (thinCutTapes {words with input := thinCutDivider::remaining}) (thinCutSlot .input) remaining⟩ : steinerUnaryThinCutMachine.Cfg) = _
  rw [thinCutTapeWrite]
  rfl

private def thinCutReadField (part : ThinCutPart) (data remaining : List ThinCutSymbol) (words : ThinCutWords)
    (safe : thinCutDivider ∉ data) :
    ThinCutRun (thinCutCfg (some (.field part)) {words with input := data++thinCutDivider::remaining})
      (thinCutCfg (some (thinCutFieldAfter part))
        (thinCutPut (thinCutPrepend [thinCutFieldPort part] data.reverse words) .input remaining)) (data.length+1) := by
  induction data generalizing words with
  | nil =>
    rw [List.reverse_nil,thinCutPrependEmpty _ (List.nodup_singleton _)]
    exact thinCutOne (thinCutReadDivider part remaining words)
  | cons symbol data ih =>
    have different : symbol ≠ thinCutDivider := fun eq => safe (eq ▸ List.mem_cons_self)
    have next := thinCutOne (thinCutReadSymbol part symbol (data++thinCutDivider::remaining) words different)
    have tail := ih (thinCutPrepend [thinCutFieldPort part] [symbol] words) (fun member => safe (List.mem_cons_of_mem _ member))
    have all := thinCutThen next tail
    rw [thinCutPrependAppend _ (List.nodup_singleton _)] at all
    simpa only [List.cons_append,List.reverse_cons,List.length_cons,Nat.add_comm] using all

private def thinCutHeld (before middle after : List ThinCutSymbol) : ThinCutWords :=
  {before := before.reverse,between := middle.reverse,after := after.reverse}

private def thinCutPrepare (before middle after interval : List ThinCutSymbol)
    (safeBefore : thinCutDivider ∉ before) (safeMiddle : thinCutDivider ∉ middle) (safeAfter : thinCutDivider ∉ after) :
    ThinCutRun (initList steinerUnaryThinCutMachine (before++thinCutDivider::(middle++thinCutDivider::(after++thinCutDivider::interval))))
      (thinCutCfg (some thinCutIntervalStart) {thinCutHeld before middle after with input := interval})
      (before.length+middle.length+after.length+3) := by
  have first := thinCutReadField .before before (middle++thinCutDivider::(after++thinCutDivider::interval)) {} safeBefore
  have second := thinCutReadField .between middle (after++thinCutDivider::interval) {before := before.reverse} safeMiddle
  have third := thinCutReadField .after after interval {before := before.reverse,between := middle.reverse} safeAfter
  simp only [thinCutFieldAfter,thinCutFieldPort,thinCutPut,thinCutGet,thinCutPrepend,List.foldl_cons,List.foldl_nil,List.append_nil]
    at first second third
  rw [thinCutInit]
  apply thinCutWithin (thinCutThen (thinCutThen first second) third)
  omega

private def thinCutFeed (before middle after active : List ThinCutSymbol) :
    ThinCutRun (thinCutCfg (some (.move .archiveActive)) {thinCutHeld before middle after with active := active})
      (thinCutCfg (some thinCutSeparatorStart) {separator := before++(active++(middle++(active++after)))})
      (before.length+middle.length+after.length+3*active.length+6) := by
  let held := thinCutHeld before middle after
  let saved := {held with firstActive := active.reverse,secondActive := active.reverse}
  let firstActive := {held with firstActive := active.reverse}
  have archive := thinCutMove .archiveActive active held
  have tail := thinCutMove .feedTail after.reverse saved
  have second := thinCutMove .feedSecondActive active.reverse {firstActive with after := [],separator := after}
  have center := thinCutMove .feedMiddle middle.reverse {firstActive with after := [],separator := active++after}
  have first := thinCutMove .feedFirstActive active.reverse {before := before.reverse,separator := middle++(active++after)}
  have start := thinCutMove .feedBefore before.reverse {separator := active++(middle++(active++after))}
  simp only [thinCutMoveSource,thinCutMoveDestination,thinCutMoveAfter,thinCutPut,thinCutGet,thinCutPrepend,
    held,saved,firstActive,thinCutHeld,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse]
    at archive tail second center first start
  apply thinCutWithin (thinCutThen (thinCutThen (thinCutThen (thinCutThen (thinCutThen archive tail) second) center) first) start)
  omega

private noncomputable def thinCutMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 55)
    (tag : StackMachineTag ThinCutSymbol ThinCutSymbol L ThinCutLabel R ThinCutRegister)
    (returnTo : ThinCutLabel) (held : ThinCutWords) (c : Turing.TM2.Cfg (fun _ : Fin k => ThinCutSymbol) L R) :
    steinerUnaryThinCutMachine.Cfg :=
  StackIndexEmbedding.configuration slot (thinCutTapes held) (tag.returningConfiguration returnTo c)

private noncomputable def thinCutMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 55)
    (tag : StackMachineTag ThinCutSymbol ThinCutSymbol L ThinCutLabel R ThinCutRegister)
    (returnTo : ThinCutLabel) (held : ThinCutWords)
    (base : L → StackMachineTag.Program (Fin k) ThinCutSymbol L R)
    (code : ThinCutLabel → StackMachineTag.Program (Fin k) ThinCutSymbol ThinCutLabel ThinCutRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, thinCutProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => ThinCutSymbol) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    ThinCutRun (thinCutMounted slot tag returnTo held a) (thinCutMounted slot tag returnTo held b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => ThinCutSymbol) L R} (step : TM2.step base c = some d) :
      steinerUnaryThinCutMachine.step (thinCutMounted slot tag returnTo held c) = some (thinCutMounted slot tag returnTo held d) := by
    have returned := tag.step_embedded_return returnTo tagged step
    have lifted := StackIndexEmbedding.step_on slot (base := code) (thinCutTapes held) (tag.returningConfiguration returnTo c)
    rw [returned] at lifted
    rcases c with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lifted
      rw [← mounted l] at lifted
      exact lifted
  have trace := iterate_map_some (thinCutMounted slot tag returnTo held) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem thinCutHeldBelow (before middle after : List ThinCutSymbol) (i : Fin 55) (below : i.val < 50) :
    thinCutTapes (thinCutHeld before middle after) i = [] := by
  have apart (j : Fin 55) (above : 50 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [thinCutTapes,thinCutHeld,apart 50 (by decide),apart 51 (by decide),apart 52 (by decide),apart 53 (by decide),apart 54 (by decide)]

private theorem thinCutBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 55) (below : ∀ i, (slot i).val < 50)
    (tag : StackMachineTag ThinCutSymbol ThinCutSymbol L ThinCutLabel R ThinCutRegister) (write : tag.writeSymbol = id)
    (returnTo label : ThinCutLabel) (before middle after : List ThinCutSymbol)
    (port : Fin k) (hostPort : ThinCutPort) (portEq : slot port = thinCutSlot hostPort)
    (word : List ThinCutSymbol) (c : Turing.TM2.Cfg (fun _ : Fin k => ThinCutSymbol) L R)
    (atLabel : (tag.returningConfiguration returnTo c).l = some label) (atRegister : tag.writeRegister c.var = thinCutInitial)
    (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    thinCutMounted slot tag returnTo (thinCutHeld before middle after) c =
      thinCutCfg (some label) (thinCutPut (thinCutHeld before middle after) hostPort word) := by
  let held := thinCutHeld before middle after
  have tapes : StackIndexEmbedding.tapesAt slot c.stk (thinCutTapes held) =
      Function.update (thinCutTapes held) (slot port) word := by
    funext i
    by_cases used : ∃ j, slot j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · rw [ite_eq_right same,Function.update_of_ne (slot.injective.ne same),thinCutHeldBelow before middle after _ (below j)]
    · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (thinCutTapes held)⟩ :
    steinerUnaryThinCutMachine.Cfg) = _
  simp only [write,List.map_id]
  rw [atLabel,atRegister,tapes,portEq,thinCutTapeWrite]
  rfl

private noncomputable def thinCutRunInterval (before middle after : List ThinCutSymbol)
    {input output : List ThinCutSymbol} {time : ℕ} (run : TM2OutputsInTime ThinCutInterval input (some output) time) :
    ThinCutRun (thinCutCfg (some thinCutIntervalStart) {thinCutHeld before middle after with input := input})
      (thinCutCfg (some (.move .archiveActive)) {thinCutHeld before middle after with active := output}) time := by
  let returnTo : ThinCutLabel := .move .archiveActive
  let held := thinCutHeld before middle after
  have below (i : Fin 46) : (thinCutIntervalSlots i).val < 50 := i.isLt.trans_le (by decide)
  have first := thinCutBoundary thinCutIntervalSlots below thinCutIntervalTag rfl returnTo thinCutIntervalStart before middle after
    5 .input rfl input (initList ThinCutInterval input) rfl rfl (fun _ => rfl)
  have last := thinCutBoundary thinCutIntervalSlots below thinCutIntervalTag rfl returnTo returnTo before middle after
    45 .active rfl output (haltList ThinCutInterval output) rfl rfl (fun _ => rfl)
  have lifted := thinCutMountRun thinCutIntervalSlots thinCutIntervalTag returnTo held ThinCutInterval.m
    thinCutIntervalCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def thinCutRunSeparator {input output : List ThinCutSymbol} {time : ℕ}
    (run : TM2OutputsInTime ThinCutSeparator input (some output) time) :
    ThinCutRun (thinCutCfg (some thinCutSeparatorStart) {separator := input})
      (haltList steinerUnaryThinCutMachine output) (time+1) := by
  have below (i : Fin 50) : (thinCutSeparatorSlots i).val < 50 := i.isLt
  have first := thinCutBoundary thinCutSeparatorSlots below thinCutSeparatorTag rfl .finish thinCutSeparatorStart [] [] []
    0 .separator rfl input (initList ThinCutSeparator input) rfl rfl (fun _ => rfl)
  have last := thinCutBoundary thinCutSeparatorSlots below thinCutSeparatorTag rfl .finish .finish [] [] []
    0 .separator rfl output (haltList ThinCutSeparator output) rfl rfl (fun _ => rfl)
  have lifted := thinCutMountRun thinCutSeparatorSlots thinCutSeparatorTag .finish (thinCutHeld [] [] []) ThinCutSeparator.m
    thinCutSeparatorCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  rw [thinCutHalt]
  exact thinCutThen lifted (thinCutOne rfl)

private theorem thinCutEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- The returned interval fits in the original graph frame, even when copied twice. -/
noncomputable def steinerUnaryThinCutTime (size : ℕ) : ℕ :=
  steinerUnaryIntervalRowsMachine_polytime.time.eval size+
    steinerUnaryThinPreparedSeparatorMachine_polytime.time.eval (2*size)+3*size+1

/-- The full native thin cut receives the original graph and current binary load table. -/
noncomputable def steinerUnaryThinCutMachine_run {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) :
    let input := encodeSteinerUnaryThinCut rows keys cells ceiling demand supply
    TM2OutputsInTime steinerUnaryThinCutMachine input (some (steinerUnaryThinCutAnswer rows keys cells ceiling demand supply))
      (steinerUnaryThinCutTime input.length) := by
  let I := encodeSteinerUnaryThinCut rows keys cells ceiling demand supply
  let X := I.length
  let A := thinCutKey demand.1.val
  let B := thinCutMiddle keys demand.2 supply
  let C := thinCutTail n cells ceiling
  let J := encodeSteinerUnaryIntervalRows rows demand
  let active := steinerIntervalArcRows rows demand
  let H := steinerUnaryIntervalRowsAnswer rows demand
  let Q := encodeSteinerUnaryThinPreparedSeparator active keys cells ceiling demand.1 demand.2 supply
  let O := steinerUnaryThinCutAnswer rows keys cells ceiling demand supply
  let p := steinerUnaryIntervalRowsMachine_polytime.time
  let q := steinerUnaryThinPreparedSeparatorMachine_polytime.time
  have size : X = A.length+B.length+C.length+J.length+3 := by
    change (A++thinCutDivider::(B++thinCutDivider::(C++thinCutDivider::J))).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have streamFits : (encodeSteinerUnaryCutRowStream rows).length ≤ J.length := by
    unfold J encodeSteinerUnaryIntervalRows
    simp only [List.length_append,List.length_cons]
    omega
  have activeFits : H.length ≤ J.length := (steinerUnaryIntervalRowsAnswer_length_le rows demand).trans streamFits
  have frame : Q = A++(H++(B++(H++C))) := thinCutHandoff active keys cells ceiling demand supply
  have preparedSize : Q.length = A.length+B.length+C.length+2*H.length := by
    rw [frame]
    simp only [List.length_append]
    omega
  have intervalTime := thinCutEvalMono p (show J.length ≤ X by omega)
  have separatorTime := thinCutEvalMono q (show Q.length ≤ 2*X by omega)
  change p.eval J.length ≤ p.eval X at intervalTime
  change q.eval Q.length ≤ q.eval (2*X) at separatorTime
  have determine := steinerUnaryIntervalRowsMachine_polytime.outputsFun ⟨n,rows,demand⟩
  change TM2OutputsInTime ThinCutInterval (J.map id) (some (H.map id)) (p.eval J.length) at determine
  have separate := steinerUnaryThinPreparedSeparatorMachine_polytime.outputsFun ⟨n,active,keys,cells,ceiling,demand.1,demand.2,supply⟩
  change TM2OutputsInTime ThinCutSeparator (Q.map id) (some (O.map id)) (q.eval Q.length) at separate
  simp only [List.map_id] at determine separate
  have prepare := thinCutPrepare A B C J (thinCutKeySafe demand.1.val) (thinCutMiddleSafe keys demand.2 supply) (thinCutTailSafe n cells ceiling)
  have interval := thinCutRunInterval A B C determine
  have restore := thinCutFeed A B C H
  rw [← frame] at restore
  have cut := thinCutRunSeparator separate
  change TM2OutputsInTime steinerUnaryThinCutMachine I (some O) (steinerUnaryThinCutTime X)
  apply thinCutWithin (thinCutThen (thinCutThen (thinCutThen prepare interval) restore) cut)
  change A.length+B.length+C.length+3+p.eval J.length+(A.length+B.length+C.length+3*H.length+6)+(q.eval Q.length+1) ≤
    p.eval X+q.eval (2*X)+3*X+1
  omega

/-- A uniform native polynomial for the original-graph thin cut. -/
noncomputable def steinerUnaryThinCutMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List (List Bool) × List Bool × (Fin n × Fin n) × ℕ =>
        match input with
        | ⟨_,rows,keys,cells,ceiling,demand,supply⟩ => encodeSteinerUnaryThinCut rows keys cells ceiling demand supply)
      id (fun input => match input with
        | ⟨_,rows,keys,cells,ceiling,demand,supply⟩ => steinerUnaryThinCutAnswer rows keys cells ceiling demand supply) where
  tm := steinerUnaryThinCutMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryIntervalRowsMachine_polytime.time+
    steinerUnaryThinPreparedSeparatorMachine_polytime.time.comp (Polynomial.C 2*Polynomial.X)+Polynomial.C 3*Polynomial.X+Polynomial.C 1
  outputsFun input := by
    rcases input with ⟨n,rows,keys,cells,ceiling,demand,supply⟩
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryThinCutTime] using
      steinerUnaryThinCutMachine_run rows keys cells ceiling demand supply

end OnlineReachabilityPreservers
