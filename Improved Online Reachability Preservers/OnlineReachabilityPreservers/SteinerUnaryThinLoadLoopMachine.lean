import OnlineReachabilityPreservers.SteinerUnaryIntervalRowsMachine
import OnlineReachabilityPreservers.SteinerUnaryThinPreparedLoadLoopMachine

/-! Compute the original ordered interval once, then complete the thin demand's load loop. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Use the computed ordered interval for every separator query of this demand. -/
def steinerThinLoadLoop {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply fuel : ℕ) : List (List Bool) × ℕ :=
  steinerThinPreparedLoadLoop (steinerIntervalArcRows rows demand) keys ceiling demand.1 demand.2 supply fuel cells

/-- The original metered interval and update loop give the same table and update count. -/
theorem steinerThinLoadLoop_binary {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (base ceiling : List Bool) (demand : Fin n × Fin n) (supply fuel : ℕ) (code : Fin n → List Bool) (width : ℕ)
    (size : binaryWordValue base = n) (numeric : ∀ vertex, binaryWordValue (code vertex) = vertex.val)
    (bounded : ∀ vertex, (code vertex).length ≤ width) :
    (binaryThinLoopWithWork (binaryEncodeArcs code rows) (binaryEncodeArcs code keys) base ceiling
      (code demand.1) (code demand.2) n supply fuel cells).1 =
      steinerThinLoadLoop rows keys cells ceiling demand supply fuel := by
  have injective : Function.Injective code := fun a b equal =>
    Fin.ext ((numeric a).symm.trans ((congrArg binaryWordValue equal).trans (numeric b)))
  unfold binaryThinLoopWithWork
  dsimp only
  rw [steinerIntervalArcRows_binary rows demand code injective width bounded]
  exact steinerThinPreparedLoadLoop_binary _ keys cells base ceiling demand.1 demand.2 supply fuel code width
    size numeric bounded

/-- For a feasible demand on duplicate-free original rows, the decoded state and count agree with the thin cover loop. -/
theorem steinerThinLoadLoop_refines {n labels width : ℕ} (rows keys : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (reachable : Reach rows.toFinset demand.1 demand.2) (simple : rows.Nodup) (complete : ∀ e, e ∈ keys)
    (code : Fin n → List Bool) (numeric : ∀ v, binaryWordValue (code v) = v.val)
    (bounded : ∀ v, (code v).length ≤ labels) (base ceiling : List Bool)
    (size : binaryWordValue base = n) (supply : binaryWordValue ceiling = rows.toFinset.card)
    (widthFits : rows.toFinset.card.log2+1 < 2^width)
    (fuel : ℕ) (table : FinThinLoadTable n) (cells : List (List Bool))
    (encoded : EncodesThinLoadTable table cells width)
    (invariant : ∀ e ∈ rows.toFinset, table.read e ≤ rows.toFinset.card.log2+1) :
    let out := steinerThinLoadLoop rows keys cells ceiling demand rows.toFinset.card fuel
    let ref := thinCoverLoop rows.toFinset demand fuel table.read
    ∃ ending : FinThinLoadTable n, EncodesThinLoadTable ending out.1 width ∧
      ending.read = ref.1 ∧ out.2 = ref.2 ∧ (∀ e ∈ rows.toFinset, ending.read e ≤ rows.toFinset.card.log2+1) :=
  steinerThinPreparedLoadLoop_refines rows.toFinset demand reachable (steinerIntervalArcRows rows demand) keys
    (steinerIntervalArcRows_toFinset rows demand) (simple.filter _) complete code numeric bounded
    base ceiling size supply widthFits fuel table cells encoded invariant

private abbrev OriginalThinLoopSymbol := SteinerGraphSeedStartSymbol
private def originalThinLoopTally : OriginalThinLoopSymbol := steinerGraphSeedWordSymbol (some true)
private def originalThinLoopFalse : OriginalThinLoopSymbol := steinerGraphSeedWordSymbol (some false)
private def originalThinLoopEnd : OriginalThinLoopSymbol := steinerGraphSeedWordSymbol none
private def originalThinLoopMark : OriginalThinLoopSymbol := Sum.inl ()
private def originalThinLoopDivider : OriginalThinLoopSymbol := Sum.inr (Sum.inr (Sum.inl true))
private def originalThinLoopPreparedDivider : OriginalThinLoopSymbol := Sum.inr (Sum.inl true)
private abbrev originalThinLoopTallies (value : ℕ) : List OriginalThinLoopSymbol := List.replicate value originalThinLoopTally
private def originalThinLoopKey (value : ℕ) : List OriginalThinLoopSymbol :=
  originalThinLoopTallies value++[originalThinLoopEnd]
private def originalThinLoopFactor (value : ℕ) : List OriginalThinLoopSymbol :=
  originalThinLoopTallies value++[originalThinLoopFalse]

private def originalThinLoopBefore (n source fuel : ℕ) : List OriginalThinLoopSymbol :=
  originalThinLoopKey fuel++(originalThinLoopFactor n++originalThinLoopKey source)

private def originalThinLoopMiddle {n : ℕ} (keys : List (Fin n × Fin n)) (target : Fin n) (supply : ℕ) :
    List OriginalThinLoopSymbol :=
  originalThinLoopMark::(originalThinLoopKey supply++(originalThinLoopKey target.val++steinerGraphSeedEarlyDivider::
    (originalThinLoopKey n++(encodeSteinerUnaryCutRowStream keys++[originalThinLoopMark]))))

private def originalThinLoopTail (n : ℕ) (cells : List (List Bool)) (ceiling : List Bool) : List OriginalThinLoopSymbol :=
  originalThinLoopMark::(originalThinLoopFactor n++originalThinLoopPreparedDivider::
    ((encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol++originalThinLoopPreparedDivider::
      originalThinLoopMark::ceiling.map (steinerGraphSeedWordSymbol ∘ some)))

/-- Three static frames surround the two ordered interval copies in the prepared loop. -/
def encodeSteinerUnaryThinLoadLoop {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply fuel : ℕ) : List OriginalThinLoopSymbol :=
  originalThinLoopBefore n demand.1.val fuel++originalThinLoopDivider::
    (originalThinLoopMiddle keys demand.2 supply++originalThinLoopDivider::
      (originalThinLoopTail n cells ceiling++originalThinLoopDivider::encodeSteinerUnaryIntervalRows rows demand))

/-- Return the number of applied cuts and the full load table after the original-graph loop. -/
def steinerUnaryThinLoadLoopAnswer {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply fuel : ℕ) : List OriginalThinLoopSymbol :=
  steinerUnaryThinPreparedLoadLoopAnswer (steinerIntervalArcRows rows demand) keys cells ceiling demand.1 demand.2 supply fuel

private theorem originalThinLoopHandoff {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply fuel : ℕ) :
    encodeSteinerUnaryThinPreparedLoadLoop active keys cells ceiling demand.1 demand.2 supply fuel =
      originalThinLoopBefore n demand.1.val fuel++(encodeSteinerUnaryCutRowStream active++
        (originalThinLoopMiddle keys demand.2 supply++(encodeSteinerUnaryCutRowStream active++
          originalThinLoopTail n cells ceiling))) := by
  let A := encodeSteinerUnaryCutRowStream active
  let T := (encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol
  let K := encodeSteinerUnaryCutRowStream keys
  let m := originalThinLoopMark
  let d := originalThinLoopPreparedDivider
  let h := originalThinLoopKey n
  let f := originalThinLoopFactor n
  let C := ceiling.map (steinerGraphSeedWordSymbol ∘ some)
  change originalThinLoopKey fuel++(f++((originalThinLoopKey demand.1.val++(A++m::
    (originalThinLoopKey supply++(originalThinLoopKey demand.2.val++steinerGraphSeedEarlyDivider::
      (h++(K++m::(A++m::f)))))))++d::(T++d::m::C))) = _
  simp only [originalThinLoopBefore,originalThinLoopMiddle,originalThinLoopTail,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private theorem originalThinLoopBeforeSafe (n source fuel : ℕ) :
    originalThinLoopDivider ∉ originalThinLoopBefore n source fuel := by
  simp [originalThinLoopBefore,originalThinLoopKey,originalThinLoopFactor,originalThinLoopTallies,originalThinLoopTally,
    originalThinLoopFalse,originalThinLoopEnd,originalThinLoopDivider,steinerGraphSeedWordSymbol]

private theorem originalThinLoopMiddleSafe {n : ℕ} (keys : List (Fin n × Fin n)) (target : Fin n) (supply : ℕ) :
    originalThinLoopDivider ∉ originalThinLoopMiddle keys target supply := by
  simp [originalThinLoopMiddle,originalThinLoopKey,originalThinLoopTallies,originalThinLoopTally,originalThinLoopEnd,
    originalThinLoopMark,originalThinLoopDivider,steinerGraphSeedEarlyDivider,encodeSteinerUnaryCutRowStream,List.mem_map,
    steinerGraphSeedWordSymbol]

private theorem originalThinLoopTailSafe (n : ℕ) (cells : List (List Bool)) (ceiling : List Bool) :
    originalThinLoopDivider ∉ originalThinLoopTail n cells ceiling := by
  simp [originalThinLoopTail,originalThinLoopFactor,originalThinLoopTallies,originalThinLoopTally,originalThinLoopFalse,
    originalThinLoopDivider,originalThinLoopPreparedDivider,originalThinLoopMark,List.mem_map,steinerGraphSeedWordSymbol]

private abbrev OriginalThinLoopInterval := steinerUnaryIntervalRowsMachine
private abbrev OriginalThinLoopSeparator := steinerUnaryThinPreparedLoadLoopMachine
private instance : Fintype OriginalThinLoopInterval.Λ := OriginalThinLoopInterval.ΛFin
private instance : Fintype OriginalThinLoopInterval.σ := OriginalThinLoopInterval.σFin
private instance : Fintype OriginalThinLoopSeparator.Λ := OriginalThinLoopSeparator.ΛFin
private instance : Fintype OriginalThinLoopSeparator.σ := OriginalThinLoopSeparator.σFin

private inductive OriginalThinLoopPart where
  | before | between | after
  deriving DecidableEq

private instance : Fintype OriginalThinLoopPart where
  elems := {.before,.between,.after}
  complete := by intro part; cases part <;> simp

private inductive OriginalThinLoopMove where
  | archiveActive | feedTail | feedSecondActive | feedMiddle | feedFirstActive | feedBefore
  deriving DecidableEq

private instance : Fintype OriginalThinLoopMove where
  elems := {.archiveActive,.feedTail,.feedSecondActive,.feedMiddle,.feedFirstActive,.feedBefore}
  complete := by intro part; cases part <;> simp

private inductive OriginalThinLoopLabel where
  | field (part : OriginalThinLoopPart) | move (part : OriginalThinLoopMove) | finish
  | interval (label : OriginalThinLoopInterval.Λ) | separate (label : OriginalThinLoopSeparator.Λ)
  deriving Fintype

private inductive OriginalThinLoopPort where
  | input | separator | answer | active | before | between | after | firstActive | secondActive
  deriving DecidableEq

private def originalThinLoopSlot : OriginalThinLoopPort → Fin 65
  | .input => 5
  | .separator => 0
  | .answer => 3
  | .active => 45
  | .before => 60
  | .between => 61
  | .after => 62
  | .firstActive => 63
  | .secondActive => 64

private abbrev OriginalThinLoopRegister := Option OriginalThinLoopSymbol × OriginalThinLoopInterval.σ × OriginalThinLoopSeparator.σ
private abbrev OriginalThinLoopCode := StackMachineTag.Program (Fin 65) OriginalThinLoopSymbol OriginalThinLoopLabel OriginalThinLoopRegister

private def originalThinLoopInitial : OriginalThinLoopRegister := (none,OriginalThinLoopInterval.initialState,OriginalThinLoopSeparator.initialState)
private def originalThinLoopNext (label : OriginalThinLoopLabel) : OriginalThinLoopCode := load (fun _ => originalThinLoopInitial) (goto fun _ => label)
private def originalThinLoopStop : OriginalThinLoopCode := load (fun _ => originalThinLoopInitial) halt
private def originalThinLoopPop (port : OriginalThinLoopPort) (rest : OriginalThinLoopCode) : OriginalThinLoopCode :=
  pop (originalThinLoopSlot port) (fun _ word => (word,OriginalThinLoopInterval.initialState,OriginalThinLoopSeparator.initialState)) rest
private def originalThinLoopKeep (ports : List OriginalThinLoopPort) (rest : OriginalThinLoopCode) : OriginalThinLoopCode :=
  ports.foldr (fun port code => push (originalThinLoopSlot port) (fun r => r.1.getD originalThinLoopDivider) code) rest

private def originalThinLoopIntervalStart : OriginalThinLoopLabel := .interval OriginalThinLoopInterval.main
private def originalThinLoopSeparatorStart : OriginalThinLoopLabel := .separate OriginalThinLoopSeparator.main

private def originalThinLoopFieldPort : OriginalThinLoopPart → OriginalThinLoopPort
  | .before => .before
  | .between => .between
  | .after => .after

private def originalThinLoopFieldAfter : OriginalThinLoopPart → OriginalThinLoopLabel
  | .before => .field .between
  | .between => .field .after
  | .after => originalThinLoopIntervalStart

private def originalThinLoopMoveSource : OriginalThinLoopMove → OriginalThinLoopPort
  | .archiveActive => .active
  | .feedTail => .after
  | .feedSecondActive => .secondActive
  | .feedMiddle => .between
  | .feedFirstActive => .firstActive
  | .feedBefore => .before

private def originalThinLoopMoveDestination : OriginalThinLoopMove → List OriginalThinLoopPort
  | .archiveActive => [.firstActive,.secondActive]
  | _ => [.separator]

private def originalThinLoopMoveAfter : OriginalThinLoopMove → Option OriginalThinLoopLabel
  | .archiveActive => some (.move .feedTail)
  | .feedTail => some (.move .feedSecondActive)
  | .feedSecondActive => some (.move .feedMiddle)
  | .feedMiddle => some (.move .feedFirstActive)
  | .feedFirstActive => some (.move .feedBefore)
  | .feedBefore => some originalThinLoopSeparatorStart

private def originalThinLoopIntervalTag :
    StackMachineTag OriginalThinLoopSymbol OriginalThinLoopSymbol OriginalThinLoopInterval.Λ OriginalThinLoopLabel OriginalThinLoopInterval.σ OriginalThinLoopRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,OriginalThinLoopSeparator.initialState)
  readRegister r := r.2.1
  writeLabel := .interval
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalThinLoopSeparatorTag :
    StackMachineTag OriginalThinLoopSymbol OriginalThinLoopSymbol OriginalThinLoopSeparator.Λ OriginalThinLoopLabel OriginalThinLoopSeparator.σ OriginalThinLoopRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,OriginalThinLoopInterval.initialState,r)
  readRegister r := r.2.2
  writeLabel := .separate
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalThinLoopSlots {k : ℕ} (upper : k ≤ 60) : Fin k ↪ Fin 65 where
  toFun i := ⟨i.val,(i.isLt.trans_le upper).trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 65 → ℕ) same)

private def originalThinLoopIntervalSlots : Fin 46 ↪ Fin 65 := originalThinLoopSlots (by decide)
private def originalThinLoopSeparatorSlots : Fin 60 ↪ Fin 65 := originalThinLoopSlots (by decide)

private def originalThinLoopIntervalCode : OriginalThinLoopLabel →
    StackMachineTag.Program (Fin 46) OriginalThinLoopSymbol OriginalThinLoopLabel OriginalThinLoopRegister
  | .interval label => originalThinLoopIntervalTag.returningStatement (.move .archiveActive) (OriginalThinLoopInterval.m label)
  | _ => halt

private def originalThinLoopSeparatorCode : OriginalThinLoopLabel →
    StackMachineTag.Program (Fin 60) OriginalThinLoopSymbol OriginalThinLoopLabel OriginalThinLoopRegister
  | .separate label => originalThinLoopSeparatorTag.returningStatement .finish (OriginalThinLoopSeparator.m label)
  | _ => halt

private def originalThinLoopProgram : OriginalThinLoopLabel → OriginalThinLoopCode
  | .field part => originalThinLoopPop .input <|
      branch (fun r => decide (r.1 = some originalThinLoopDivider)) (originalThinLoopNext (originalThinLoopFieldAfter part))
        (originalThinLoopKeep [originalThinLoopFieldPort part] (originalThinLoopNext (.field part)))
  | .move part => originalThinLoopPop (originalThinLoopMoveSource part) <|
      branch (fun r => r.1.isSome) (originalThinLoopKeep (originalThinLoopMoveDestination part) (originalThinLoopNext (.move part)))
        ((originalThinLoopMoveAfter part).elim originalThinLoopStop originalThinLoopNext)
  | .interval label => StackIndexEmbedding.statement originalThinLoopIntervalSlots (originalThinLoopIntervalCode (.interval label))
  | .separate label => StackIndexEmbedding.statement originalThinLoopSeparatorSlots (originalThinLoopSeparatorCode (.separate label))
  | .finish => originalThinLoopStop

/-- The native interval output is copied into both places in the exact separator frame. -/
abbrev steinerUnaryThinLoadLoopMachine : FinTM2 where
  K := Fin 65
  k₀ := 5
  k₁ := 3
  Γ _ := OriginalThinLoopSymbol
  Λ := OriginalThinLoopLabel
  main := .field .before
  σ := OriginalThinLoopRegister
  initialState := originalThinLoopInitial
  m := originalThinLoopProgram

@[ext]
private structure OriginalThinLoopWords where
  input : List OriginalThinLoopSymbol := []
  separator : List OriginalThinLoopSymbol := []
  answer : List OriginalThinLoopSymbol := []
  active : List OriginalThinLoopSymbol := []
  before : List OriginalThinLoopSymbol := []
  between : List OriginalThinLoopSymbol := []
  after : List OriginalThinLoopSymbol := []
  firstActive : List OriginalThinLoopSymbol := []
  secondActive : List OriginalThinLoopSymbol := []

private def originalThinLoopGet (words : OriginalThinLoopWords) : OriginalThinLoopPort → List OriginalThinLoopSymbol
  | .input => words.input
  | .separator => words.separator
  | .answer => words.answer
  | .active => words.active
  | .before => words.before
  | .between => words.between
  | .after => words.after
  | .firstActive => words.firstActive
  | .secondActive => words.secondActive

private def originalThinLoopPut (words : OriginalThinLoopWords) (port : OriginalThinLoopPort) (word : List OriginalThinLoopSymbol) : OriginalThinLoopWords :=
  match port with
  | .input => {words with input := word}
  | .separator => {words with separator := word}
  | .answer => {words with answer := word}
  | .active => {words with active := word}
  | .before => {words with before := word}
  | .between => {words with between := word}
  | .after => {words with after := word}
  | .firstActive => {words with firstActive := word}
  | .secondActive => {words with secondActive := word}

private def originalThinLoopTapes (words : OriginalThinLoopWords) (i : Fin 65) : List OriginalThinLoopSymbol :=
  if i = 5 then words.input else if i = 0 then words.separator else if i = 3 then words.answer else if i = 45 then words.active
  else if i = 60 then words.before else if i = 61 then words.between else if i = 62 then words.after
  else if i = 63 then words.firstActive else if i = 64 then words.secondActive else []

private def originalThinLoopCfg (label : Option OriginalThinLoopLabel) (words : OriginalThinLoopWords) : steinerUnaryThinLoadLoopMachine.Cfg :=
  ⟨label,originalThinLoopInitial,originalThinLoopTapes words⟩

private abbrev OriginalThinLoopRun (a b : steinerUnaryThinLoadLoopMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinLoadLoopMachine.step a (some b) time

private def originalThinLoopOne {a b : steinerUnaryThinLoadLoopMachine.Cfg}
    (step : steinerUnaryThinLoadLoopMachine.step a = some b) : OriginalThinLoopRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def originalThinLoopThen {a b c : steinerUnaryThinLoadLoopMachine.Cfg} {x y : ℕ}
    (first : OriginalThinLoopRun a b x) (second : OriginalThinLoopRun b c y) : OriginalThinLoopRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def originalThinLoopWithin {a b : steinerUnaryThinLoadLoopMachine.Cfg} {x y : ℕ}
    (run : OriginalThinLoopRun a b x) (fits : x ≤ y) : OriginalThinLoopRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem originalThinLoopTapeRead (words : OriginalThinLoopWords) (port : OriginalThinLoopPort) :
    originalThinLoopTapes words (originalThinLoopSlot port) = originalThinLoopGet words port := by
  cases port <;> rfl

private theorem originalThinLoopTapeWrite (words : OriginalThinLoopWords) (port : OriginalThinLoopPort) (data : List OriginalThinLoopSymbol) :
    Function.update (originalThinLoopTapes words) (originalThinLoopSlot port) data =
      originalThinLoopTapes (originalThinLoopPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem originalThinLoopGetPut (words : OriginalThinLoopWords) (port read : OriginalThinLoopPort) (data : List OriginalThinLoopSymbol) :
    originalThinLoopGet (originalThinLoopPut words port data) read = if read = port then data else originalThinLoopGet words read := by
  cases port <;> cases read <;> rfl

private theorem originalThinLoopPutPut (words : OriginalThinLoopWords) (port : OriginalThinLoopPort)
    (first second : List OriginalThinLoopSymbol) :
    originalThinLoopPut (originalThinLoopPut words port first) port second = originalThinLoopPut words port second := by
  cases port <;> rfl

private theorem originalThinLoopWordsEq {a b : OriginalThinLoopWords} (equal : ∀ port, originalThinLoopGet a port = originalThinLoopGet b port) :
    a = b :=
  OriginalThinLoopWords.ext (equal .input) (equal .separator) (equal .answer) (equal .active) (equal .before) (equal .between)
    (equal .after) (equal .firstActive) (equal .secondActive)

private def originalThinLoopPrepend (ports : List OriginalThinLoopPort) (data : List OriginalThinLoopSymbol)
    (words : OriginalThinLoopWords) : OriginalThinLoopWords :=
  ports.foldl (fun ws port => originalThinLoopPut ws port (data++originalThinLoopGet ws port)) words

private theorem originalThinLoopPrependRead (ports : List OriginalThinLoopPort) (unique : ports.Nodup)
    (data : List OriginalThinLoopSymbol) (words : OriginalThinLoopWords) (port : OriginalThinLoopPort) :
    originalThinLoopGet (originalThinLoopPrepend ports data words) port =
      if port ∈ ports then data++originalThinLoopGet words port else originalThinLoopGet words port := by
  induction ports generalizing words with
  | nil => simp [originalThinLoopPrepend]
  | cons first rest ih =>
    let next := originalThinLoopPut words first (data++originalThinLoopGet words first)
    have separate := List.nodup_cons.mp unique
    change originalThinLoopGet (originalThinLoopPrepend rest data next) port =
      if port ∈ first::rest then data++originalThinLoopGet words port else originalThinLoopGet words port
    rw [ih separate.2,originalThinLoopGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem originalThinLoopPrependEmpty (ports : List OriginalThinLoopPort) (unique : ports.Nodup) (words : OriginalThinLoopWords) :
    originalThinLoopPrepend ports [] words = words := by
  apply originalThinLoopWordsEq
  intro port
  simp only [originalThinLoopPrependRead ports unique,List.nil_append,ite_self]

private theorem originalThinLoopPrependAppend (ports : List OriginalThinLoopPort) (unique : ports.Nodup)
    (first second : List OriginalThinLoopSymbol) (words : OriginalThinLoopWords) :
    originalThinLoopPrepend ports first (originalThinLoopPrepend ports second words) = originalThinLoopPrepend ports (first++second) words := by
  apply originalThinLoopWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [originalThinLoopPrependRead ports unique,present,List.append_assoc]

private theorem originalThinLoopPrependWrite (ports : List OriginalThinLoopPort) (unique : ports.Nodup)
    (part : OriginalThinLoopPort) (apart : part ∉ ports) (prefixWord data : List OriginalThinLoopSymbol) (words : OriginalThinLoopWords) :
    originalThinLoopPrepend ports prefixWord (originalThinLoopPut words part data) =
      originalThinLoopPut (originalThinLoopPrepend ports prefixWord words) part data := by
  apply originalThinLoopWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [originalThinLoopPrependRead ports unique,originalThinLoopGetPut,apart]
  · simp [originalThinLoopPrependRead ports unique,originalThinLoopGetPut,same]

private theorem originalThinLoopKeepStepAux (ports : List OriginalThinLoopPort) (symbol : OriginalThinLoopSymbol)
    (rest : OriginalThinLoopCode) (words : OriginalThinLoopWords) :
    TM2.stepAux (originalThinLoopKeep ports rest)
        (some symbol,OriginalThinLoopInterval.initialState,OriginalThinLoopSeparator.initialState)
        (originalThinLoopTapes words) =
      TM2.stepAux rest
        (some symbol,OriginalThinLoopInterval.initialState,OriginalThinLoopSeparator.initialState)
        (originalThinLoopTapes (originalThinLoopPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (originalThinLoopKeep ports rest) _ (Function.update (originalThinLoopTapes words) (originalThinLoopSlot port)
        (symbol::originalThinLoopTapes words (originalThinLoopSlot port))) = _
    rw [originalThinLoopTapeRead,originalThinLoopTapeWrite]
    exact ih _

private theorem originalThinLoopMoveUnique (part : OriginalThinLoopMove) : (originalThinLoopMoveDestination part).Nodup := by
  cases part <;> decide +revert

private theorem originalThinLoopMoveApart (part : OriginalThinLoopMove) : originalThinLoopMoveSource part ∉ originalThinLoopMoveDestination part := by
  cases part <;> decide +revert

private theorem originalThinLoopMoveOne (part : OriginalThinLoopMove) (symbol : OriginalThinLoopSymbol) (tail : List OriginalThinLoopSymbol)
    (words : OriginalThinLoopWords) :
    steinerUnaryThinLoadLoopMachine.step
      (originalThinLoopCfg (some (.move part)) (originalThinLoopPut words (originalThinLoopMoveSource part) (symbol::tail))) =
      some (originalThinLoopCfg (some (.move part))
        (originalThinLoopPut (originalThinLoopPrepend (originalThinLoopMoveDestination part) [symbol] words) (originalThinLoopMoveSource part) tail)) := by
  change some (TM2.stepAux (originalThinLoopProgram (.move part)) originalThinLoopInitial
    (originalThinLoopTapes (originalThinLoopPut words (originalThinLoopMoveSource part) (symbol::tail)))) = _
  simp only [originalThinLoopProgram,originalThinLoopPop,TM2.stepAux,originalThinLoopTapeRead,originalThinLoopGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,originalThinLoopTapeWrite,originalThinLoopPutPut]
  rw [originalThinLoopKeepStepAux,originalThinLoopPrependWrite _ (originalThinLoopMoveUnique part) _ (originalThinLoopMoveApart part)]
  rfl

private theorem originalThinLoopMoveLast (part : OriginalThinLoopMove) (words : OriginalThinLoopWords) :
    steinerUnaryThinLoadLoopMachine.step
      (originalThinLoopCfg (some (.move part)) (originalThinLoopPut words (originalThinLoopMoveSource part) [])) =
      some (originalThinLoopCfg (originalThinLoopMoveAfter part) (originalThinLoopPut words (originalThinLoopMoveSource part) [])) := by
  change some (TM2.stepAux (originalThinLoopProgram (.move part)) originalThinLoopInitial
    (originalThinLoopTapes (originalThinLoopPut words (originalThinLoopMoveSource part) []))) = _
  simp only [originalThinLoopProgram,originalThinLoopPop,TM2.stepAux,originalThinLoopTapeRead,originalThinLoopGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,originalThinLoopTapeWrite,originalThinLoopPutPut]
  cases originalThinLoopMoveAfter part <;> rfl

private def originalThinLoopMove (part : OriginalThinLoopMove) (word : List OriginalThinLoopSymbol) (words : OriginalThinLoopWords) :
    OriginalThinLoopRun (originalThinLoopCfg (some (.move part)) (originalThinLoopPut words (originalThinLoopMoveSource part) word))
      (originalThinLoopCfg (originalThinLoopMoveAfter part) (originalThinLoopPut
        (originalThinLoopPrepend (originalThinLoopMoveDestination part) word.reverse words) (originalThinLoopMoveSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,originalThinLoopPrependEmpty _ (originalThinLoopMoveUnique part)]
    exact originalThinLoopOne (originalThinLoopMoveLast part words)
  | cons symbol word ih =>
    have first := originalThinLoopOne (originalThinLoopMoveOne part symbol word words)
    have all := originalThinLoopThen first (ih (originalThinLoopPrepend (originalThinLoopMoveDestination part) [symbol] words))
    rw [originalThinLoopPrependAppend _ (originalThinLoopMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem originalThinLoopInit (word : List OriginalThinLoopSymbol) :
    initList steinerUnaryThinLoadLoopMachine word = originalThinLoopCfg (some (.field .before)) {input := word} := by
  apply congrArg (fun stk : Fin 65 → List OriginalThinLoopSymbol =>
    (⟨some (.field .before),originalThinLoopInitial,stk⟩ : steinerUnaryThinLoadLoopMachine.Cfg))
  funext i
  simp [steinerUnaryThinLoadLoopMachine,originalThinLoopTapes]

private theorem originalThinLoopHalt (word : List OriginalThinLoopSymbol) :
    haltList steinerUnaryThinLoadLoopMachine word = originalThinLoopCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 65 → List OriginalThinLoopSymbol =>
    (⟨none,originalThinLoopInitial,stk⟩ : steinerUnaryThinLoadLoopMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem originalThinLoopFieldApart (part : OriginalThinLoopPart) : OriginalThinLoopPort.input ∉ [originalThinLoopFieldPort part] := by
  cases part <;> decide

private theorem originalThinLoopReadSymbol (part : OriginalThinLoopPart) (symbol : OriginalThinLoopSymbol) (remaining : List OriginalThinLoopSymbol)
    (words : OriginalThinLoopWords) (different : symbol ≠ originalThinLoopDivider) :
    steinerUnaryThinLoadLoopMachine.step (originalThinLoopCfg (some (.field part)) {words with input := symbol::remaining}) =
      some (originalThinLoopCfg (some (.field part))
        (originalThinLoopPut (originalThinLoopPrepend [originalThinLoopFieldPort part] [symbol] words) .input remaining)) := by
  change some (TM2.stepAux (originalThinLoopProgram (.field part)) originalThinLoopInitial (originalThinLoopTapes (originalThinLoopPut words .input (symbol::remaining)))) = _
  simp only [originalThinLoopProgram,originalThinLoopPop,TM2.stepAux,originalThinLoopTapeRead,originalThinLoopGetPut,ite_true,List.head?_cons,List.tail_cons,
    Option.some.injEq,different,decide_false,Bool.cond_false,originalThinLoopTapeWrite,originalThinLoopPutPut]
  rw [originalThinLoopKeepStepAux,originalThinLoopPrependWrite _ (List.nodup_singleton _) _ (originalThinLoopFieldApart part)]
  rfl

private theorem originalThinLoopReadDivider (part : OriginalThinLoopPart) (remaining : List OriginalThinLoopSymbol) (words : OriginalThinLoopWords) :
    steinerUnaryThinLoadLoopMachine.step (originalThinLoopCfg (some (.field part)) {words with input := originalThinLoopDivider::remaining}) =
      some (originalThinLoopCfg (some (originalThinLoopFieldAfter part)) {words with input := remaining}) := by
  change some (⟨some (originalThinLoopFieldAfter part),originalThinLoopInitial,Function.update
    (originalThinLoopTapes {words with input := originalThinLoopDivider::remaining}) (originalThinLoopSlot .input) remaining⟩ : steinerUnaryThinLoadLoopMachine.Cfg) = _
  rw [originalThinLoopTapeWrite]
  rfl

private def originalThinLoopReadField (part : OriginalThinLoopPart) (data remaining : List OriginalThinLoopSymbol) (words : OriginalThinLoopWords)
    (safe : originalThinLoopDivider ∉ data) :
    OriginalThinLoopRun (originalThinLoopCfg (some (.field part)) {words with input := data++originalThinLoopDivider::remaining})
      (originalThinLoopCfg (some (originalThinLoopFieldAfter part))
        (originalThinLoopPut (originalThinLoopPrepend [originalThinLoopFieldPort part] data.reverse words) .input remaining)) (data.length+1) := by
  induction data generalizing words with
  | nil =>
    rw [List.reverse_nil,originalThinLoopPrependEmpty _ (List.nodup_singleton _)]
    exact originalThinLoopOne (originalThinLoopReadDivider part remaining words)
  | cons symbol data ih =>
    have different : symbol ≠ originalThinLoopDivider := fun eq => safe (eq ▸ List.mem_cons_self)
    have next := originalThinLoopOne (originalThinLoopReadSymbol part symbol (data++originalThinLoopDivider::remaining) words different)
    have tail := ih (originalThinLoopPrepend [originalThinLoopFieldPort part] [symbol] words) (fun member => safe (List.mem_cons_of_mem _ member))
    have all := originalThinLoopThen next tail
    rw [originalThinLoopPrependAppend _ (List.nodup_singleton _)] at all
    simpa only [List.cons_append,List.reverse_cons,List.length_cons,Nat.add_comm] using all

private def originalThinLoopHeld (before middle after : List OriginalThinLoopSymbol) : OriginalThinLoopWords :=
  {before := before.reverse,between := middle.reverse,after := after.reverse}

private def originalThinLoopPrepare (before middle after interval : List OriginalThinLoopSymbol)
    (safeBefore : originalThinLoopDivider ∉ before) (safeMiddle : originalThinLoopDivider ∉ middle) (safeAfter : originalThinLoopDivider ∉ after) :
    OriginalThinLoopRun (initList steinerUnaryThinLoadLoopMachine (before++originalThinLoopDivider::(middle++originalThinLoopDivider::(after++originalThinLoopDivider::interval))))
      (originalThinLoopCfg (some originalThinLoopIntervalStart) {originalThinLoopHeld before middle after with input := interval})
      (before.length+middle.length+after.length+3) := by
  have first := originalThinLoopReadField .before before (middle++originalThinLoopDivider::(after++originalThinLoopDivider::interval)) {} safeBefore
  have second := originalThinLoopReadField .between middle (after++originalThinLoopDivider::interval) {before := before.reverse} safeMiddle
  have third := originalThinLoopReadField .after after interval {before := before.reverse,between := middle.reverse} safeAfter
  simp only [originalThinLoopFieldAfter,originalThinLoopFieldPort,originalThinLoopPut,originalThinLoopGet,originalThinLoopPrepend,List.foldl_cons,List.foldl_nil,List.append_nil]
    at first second third
  rw [originalThinLoopInit]
  apply originalThinLoopWithin (originalThinLoopThen (originalThinLoopThen first second) third)
  omega

private def originalThinLoopFeed (before middle after active : List OriginalThinLoopSymbol) :
    OriginalThinLoopRun (originalThinLoopCfg (some (.move .archiveActive)) {originalThinLoopHeld before middle after with active := active})
      (originalThinLoopCfg (some originalThinLoopSeparatorStart) {separator := before++(active++(middle++(active++after)))})
      (before.length+middle.length+after.length+3*active.length+6) := by
  let held := originalThinLoopHeld before middle after
  let saved := {held with firstActive := active.reverse,secondActive := active.reverse}
  let firstActive := {held with firstActive := active.reverse}
  have archive := originalThinLoopMove .archiveActive active held
  have tail := originalThinLoopMove .feedTail after.reverse saved
  have second := originalThinLoopMove .feedSecondActive active.reverse {firstActive with after := [],separator := after}
  have center := originalThinLoopMove .feedMiddle middle.reverse {firstActive with after := [],separator := active++after}
  have first := originalThinLoopMove .feedFirstActive active.reverse {before := before.reverse,separator := middle++(active++after)}
  have start := originalThinLoopMove .feedBefore before.reverse {separator := active++(middle++(active++after))}
  simp only [originalThinLoopMoveSource,originalThinLoopMoveDestination,originalThinLoopMoveAfter,originalThinLoopPut,originalThinLoopGet,originalThinLoopPrepend,
    held,saved,firstActive,originalThinLoopHeld,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse]
    at archive tail second center first start
  apply originalThinLoopWithin (originalThinLoopThen (originalThinLoopThen (originalThinLoopThen (originalThinLoopThen (originalThinLoopThen archive tail) second) center) first) start)
  omega

private noncomputable def originalThinLoopMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 65)
    (tag : StackMachineTag OriginalThinLoopSymbol OriginalThinLoopSymbol L OriginalThinLoopLabel R OriginalThinLoopRegister)
    (returnTo : OriginalThinLoopLabel) (held : OriginalThinLoopWords) (c : Turing.TM2.Cfg (fun _ : Fin k => OriginalThinLoopSymbol) L R) :
    steinerUnaryThinLoadLoopMachine.Cfg :=
  StackIndexEmbedding.configuration slot (originalThinLoopTapes held) (tag.returningConfiguration returnTo c)

private noncomputable def originalThinLoopMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 65)
    (tag : StackMachineTag OriginalThinLoopSymbol OriginalThinLoopSymbol L OriginalThinLoopLabel R OriginalThinLoopRegister)
    (returnTo : OriginalThinLoopLabel) (held : OriginalThinLoopWords)
    (base : L → StackMachineTag.Program (Fin k) OriginalThinLoopSymbol L R)
    (code : OriginalThinLoopLabel → StackMachineTag.Program (Fin k) OriginalThinLoopSymbol OriginalThinLoopLabel OriginalThinLoopRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, originalThinLoopProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => OriginalThinLoopSymbol) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    OriginalThinLoopRun (originalThinLoopMounted slot tag returnTo held a) (originalThinLoopMounted slot tag returnTo held b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => OriginalThinLoopSymbol) L R} (step : TM2.step base c = some d) :
      steinerUnaryThinLoadLoopMachine.step (originalThinLoopMounted slot tag returnTo held c) = some (originalThinLoopMounted slot tag returnTo held d) := by
    have returned := tag.step_embedded_return returnTo tagged step
    have lifted := StackIndexEmbedding.step_on slot (base := code) (originalThinLoopTapes held) (tag.returningConfiguration returnTo c)
    rw [returned] at lifted
    rcases c with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lifted
      rw [← mounted l] at lifted
      exact lifted
  have trace := iterate_map_some (originalThinLoopMounted slot tag returnTo held) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem originalThinLoopHeldBelow (before middle after : List OriginalThinLoopSymbol) (i : Fin 65) (below : i.val < 60) :
    originalThinLoopTapes (originalThinLoopHeld before middle after) i = [] := by
  have apart (j : Fin 65) (above : 60 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [originalThinLoopTapes,originalThinLoopHeld,apart 60 (by decide),apart 61 (by decide),apart 62 (by decide),apart 63 (by decide),apart 64 (by decide)]

private theorem originalThinLoopBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 65) (below : ∀ i, (slot i).val < 60)
    (tag : StackMachineTag OriginalThinLoopSymbol OriginalThinLoopSymbol L OriginalThinLoopLabel R OriginalThinLoopRegister) (write : tag.writeSymbol = id)
    (returnTo label : OriginalThinLoopLabel) (before middle after : List OriginalThinLoopSymbol)
    (port : Fin k) (hostPort : OriginalThinLoopPort) (portEq : slot port = originalThinLoopSlot hostPort)
    (word : List OriginalThinLoopSymbol) (c : Turing.TM2.Cfg (fun _ : Fin k => OriginalThinLoopSymbol) L R)
    (atLabel : (tag.returningConfiguration returnTo c).l = some label) (atRegister : tag.writeRegister c.var = originalThinLoopInitial)
    (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    originalThinLoopMounted slot tag returnTo (originalThinLoopHeld before middle after) c =
      originalThinLoopCfg (some label) (originalThinLoopPut (originalThinLoopHeld before middle after) hostPort word) := by
  let held := originalThinLoopHeld before middle after
  have tapes : StackIndexEmbedding.tapesAt slot c.stk (originalThinLoopTapes held) =
      Function.update (originalThinLoopTapes held) (slot port) word := by
    funext i
    by_cases used : ∃ j, slot j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · rw [ite_eq_right same,Function.update_of_ne (slot.injective.ne same),originalThinLoopHeldBelow before middle after _ (below j)]
    · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (originalThinLoopTapes held)⟩ :
    steinerUnaryThinLoadLoopMachine.Cfg) = _
  simp only [write,List.map_id]
  rw [atLabel,atRegister,tapes,portEq,originalThinLoopTapeWrite]
  rfl

private noncomputable def originalThinLoopRunInterval (before middle after : List OriginalThinLoopSymbol)
    {input output : List OriginalThinLoopSymbol} {time : ℕ} (run : TM2OutputsInTime OriginalThinLoopInterval input (some output) time) :
    OriginalThinLoopRun (originalThinLoopCfg (some originalThinLoopIntervalStart) {originalThinLoopHeld before middle after with input := input})
      (originalThinLoopCfg (some (.move .archiveActive)) {originalThinLoopHeld before middle after with active := output}) time := by
  let returnTo : OriginalThinLoopLabel := .move .archiveActive
  let held := originalThinLoopHeld before middle after
  have below (i : Fin 46) : (originalThinLoopIntervalSlots i).val < 60 := i.isLt.trans_le (by decide)
  have first := originalThinLoopBoundary originalThinLoopIntervalSlots below originalThinLoopIntervalTag rfl returnTo originalThinLoopIntervalStart before middle after
    5 .input rfl input (initList OriginalThinLoopInterval input) rfl rfl (fun _ => rfl)
  have last := originalThinLoopBoundary originalThinLoopIntervalSlots below originalThinLoopIntervalTag rfl returnTo returnTo before middle after
    45 .active rfl output (haltList OriginalThinLoopInterval output) rfl rfl (fun _ => rfl)
  have lifted := originalThinLoopMountRun originalThinLoopIntervalSlots originalThinLoopIntervalTag returnTo held OriginalThinLoopInterval.m
    originalThinLoopIntervalCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def originalThinLoopRunSeparator {input output : List OriginalThinLoopSymbol} {time : ℕ}
    (run : TM2OutputsInTime OriginalThinLoopSeparator input (some output) time) :
    OriginalThinLoopRun (originalThinLoopCfg (some originalThinLoopSeparatorStart) {separator := input})
      (haltList steinerUnaryThinLoadLoopMachine output) (time+1) := by
  have below (i : Fin 60) : (originalThinLoopSeparatorSlots i).val < 60 := i.isLt
  have first := originalThinLoopBoundary originalThinLoopSeparatorSlots below originalThinLoopSeparatorTag rfl .finish originalThinLoopSeparatorStart [] [] []
    0 .separator rfl input (initList OriginalThinLoopSeparator input) rfl rfl (fun _ => rfl)
  have last := originalThinLoopBoundary originalThinLoopSeparatorSlots below originalThinLoopSeparatorTag rfl .finish .finish [] [] []
    3 .answer rfl output (haltList OriginalThinLoopSeparator output) rfl rfl (fun _ => rfl)
  have lifted := originalThinLoopMountRun originalThinLoopSeparatorSlots originalThinLoopSeparatorTag .finish (originalThinLoopHeld [] [] []) OriginalThinLoopSeparator.m
    originalThinLoopSeparatorCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  rw [originalThinLoopHalt]
  exact originalThinLoopThen lifted (originalThinLoopOne rfl)

private theorem originalThinLoopEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- The returned interval fits in the original graph frame, even when copied twice. -/
noncomputable def steinerUnaryThinLoadLoopTime (size : ℕ) : ℕ :=
  steinerUnaryIntervalRowsMachine_polytime.time.eval size+
    steinerUnaryThinPreparedLoadLoopMachine_polytime.time.eval (2*size)+3*size+1

/-- The full thin load loop receives the original graph and current binary load table. -/
noncomputable def steinerUnaryThinLoadLoopMachine_run {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply fuel : ℕ) :
    let input := encodeSteinerUnaryThinLoadLoop rows keys cells ceiling demand supply fuel
    TM2OutputsInTime steinerUnaryThinLoadLoopMachine input (some (steinerUnaryThinLoadLoopAnswer rows keys cells ceiling demand supply fuel))
      (steinerUnaryThinLoadLoopTime input.length) := by
  let I := encodeSteinerUnaryThinLoadLoop rows keys cells ceiling demand supply fuel
  let X := I.length
  let A := originalThinLoopBefore n demand.1.val fuel
  let B := originalThinLoopMiddle keys demand.2 supply
  let C := originalThinLoopTail n cells ceiling
  let J := encodeSteinerUnaryIntervalRows rows demand
  let active := steinerIntervalArcRows rows demand
  let H := steinerUnaryIntervalRowsAnswer rows demand
  let Q := encodeSteinerUnaryThinPreparedLoadLoop active keys cells ceiling demand.1 demand.2 supply fuel
  let O := steinerUnaryThinLoadLoopAnswer rows keys cells ceiling demand supply fuel
  let p := steinerUnaryIntervalRowsMachine_polytime.time
  let q := steinerUnaryThinPreparedLoadLoopMachine_polytime.time
  have size : X = A.length+B.length+C.length+J.length+3 := by
    change (A++originalThinLoopDivider::(B++originalThinLoopDivider::(C++originalThinLoopDivider::J))).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have streamFits : (encodeSteinerUnaryCutRowStream rows).length ≤ J.length := by
    unfold J encodeSteinerUnaryIntervalRows
    simp only [List.length_append,List.length_cons]
    omega
  have activeFits : H.length ≤ J.length := (steinerUnaryIntervalRowsAnswer_length_le rows demand).trans streamFits
  have frame : Q = A++(H++(B++(H++C))) := originalThinLoopHandoff active keys cells ceiling demand supply fuel
  have preparedSize : Q.length = A.length+B.length+C.length+2*H.length := by
    rw [frame]
    simp only [List.length_append]
    omega
  have intervalTime := originalThinLoopEvalMono p (show J.length ≤ X by omega)
  have separatorTime := originalThinLoopEvalMono q (show Q.length ≤ 2*X by omega)
  change p.eval J.length ≤ p.eval X at intervalTime
  change q.eval Q.length ≤ q.eval (2*X) at separatorTime
  have determine := steinerUnaryIntervalRowsMachine_polytime.outputsFun ⟨n,rows,demand⟩
  change TM2OutputsInTime OriginalThinLoopInterval (J.map id) (some (H.map id)) (p.eval J.length) at determine
  have separate := steinerUnaryThinPreparedLoadLoopMachine_polytime.outputsFun ⟨n,active,keys,cells,ceiling,demand.1,demand.2,supply,fuel⟩
  change TM2OutputsInTime OriginalThinLoopSeparator (Q.map id) (some (O.map id)) (q.eval Q.length) at separate
  simp only [List.map_id] at determine separate
  have prepare := originalThinLoopPrepare A B C J (originalThinLoopBeforeSafe n demand.1.val fuel) (originalThinLoopMiddleSafe keys demand.2 supply) (originalThinLoopTailSafe n cells ceiling)
  have interval := originalThinLoopRunInterval A B C determine
  have restore := originalThinLoopFeed A B C H
  rw [← frame] at restore
  have cut := originalThinLoopRunSeparator separate
  change TM2OutputsInTime steinerUnaryThinLoadLoopMachine I (some O) (steinerUnaryThinLoadLoopTime X)
  apply originalThinLoopWithin (originalThinLoopThen (originalThinLoopThen (originalThinLoopThen prepare interval) restore) cut)
  change A.length+B.length+C.length+3+p.eval J.length+(A.length+B.length+C.length+3*H.length+6)+(q.eval Q.length+1) ≤
    p.eval X+q.eval (2*X)+3*X+1
  omega

/-- A uniform native polynomial for the original-graph thin load loop. -/
noncomputable def steinerUnaryThinLoadLoopMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List (List Bool) × List Bool × (Fin n × Fin n) × ℕ × ℕ =>
        match input with
        | ⟨_,rows,keys,cells,ceiling,demand,supply,fuel⟩ => encodeSteinerUnaryThinLoadLoop rows keys cells ceiling demand supply fuel)
      id (fun input => match input with
        | ⟨_,rows,keys,cells,ceiling,demand,supply,fuel⟩ => steinerUnaryThinLoadLoopAnswer rows keys cells ceiling demand supply fuel) where
  tm := steinerUnaryThinLoadLoopMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryIntervalRowsMachine_polytime.time+
    steinerUnaryThinPreparedLoadLoopMachine_polytime.time.comp (Polynomial.C 2*Polynomial.X)+Polynomial.C 3*Polynomial.X+Polynomial.C 1
  outputsFun input := by
    rcases input with ⟨n,rows,keys,cells,ceiling,demand,supply,fuel⟩
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryThinLoadLoopTime] using
      steinerUnaryThinLoadLoopMachine_run rows keys cells ceiling demand supply fuel

/-- Split the original-graph request immediately before and after its load table. -/
def encodeSteinerUnaryThinLoadLoopCellFrame {n : ℕ} (rows keys : List (Fin n × Fin n))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply fuel : ℕ) :
    List OriginalThinLoopSymbol × List OriginalThinLoopSymbol :=
  (originalThinLoopBefore n demand.1.val fuel++originalThinLoopDivider::
      (originalThinLoopMiddle keys demand.2 supply++originalThinLoopDivider::
        (originalThinLoopMark::(originalThinLoopFactor n++[originalThinLoopPreparedDivider]))),
    originalThinLoopPreparedDivider::originalThinLoopMark::
      (ceiling.map (steinerGraphSeedWordSymbol ∘ some)++originalThinLoopDivider::encodeSteinerUnaryIntervalRows rows demand))

theorem encodeSteinerUnaryThinLoadLoop_cells {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply fuel : ℕ) :
    let frame := encodeSteinerUnaryThinLoadLoopCellFrame rows keys ceiling demand supply fuel
    encodeSteinerUnaryThinLoadLoop rows keys cells ceiling demand supply fuel =
      frame.1++(encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol++frame.2 := by
  simp only [encodeSteinerUnaryThinLoadLoop,encodeSteinerUnaryThinLoadLoopCellFrame,originalThinLoopTail,
    List.append_assoc,List.cons_append,List.nil_append]

theorem encodeSteinerUnaryThinLoadLoopCellFrame_prefix_ne_nil {n : ℕ} (rows keys : List (Fin n × Fin n))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply fuel : ℕ) :
    (encodeSteinerUnaryThinLoadLoopCellFrame rows keys ceiling demand supply fuel).1 ≠ [] := by
  simp [encodeSteinerUnaryThinLoadLoopCellFrame,List.append_eq_nil_iff]

end OnlineReachabilityPreservers
