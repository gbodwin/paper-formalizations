import OnlineReachabilityPreservers.SteinerBinaryThinLoopWork
import OnlineReachabilityPreservers.SteinerUnaryThinPreparedLoadStepMachine

/-! Repeat the prepared thin separator on the table returned by the preceding update. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Stop on fuel exhaustion or the first empty reply. A returned cut adds one to the update count. -/
def steinerThinPreparedLoadLoop {n : ℕ} (active keys : List (Fin n × Fin n)) (ceiling : List Bool)
    (source target : Fin n) (supply : ℕ) : ℕ → List (List Bool) → List (List Bool) × ℕ
  | 0, cells => (cells,0)
  | fuel+1, cells =>
    match steinerThinPreparedLoadStep active keys cells ceiling source target supply with
    | none => (cells,0)
    | some next =>
      let tail := steinerThinPreparedLoadLoop active keys ceiling source target supply fuel next
      (tail.1,tail.2+1)

/-- The finished table and the update count agree with the bit-metered loop. -/
theorem steinerThinPreparedLoadLoop_binary {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (base ceiling : List Bool) (source target : Fin n) (supply fuel : ℕ) (code : Fin n → List Bool) (width : ℕ)
    (size : binaryWordValue base = n) (numeric : ∀ vertex, binaryWordValue (code vertex) = vertex.val)
    (bounded : ∀ vertex, (code vertex).length ≤ width) :
    (binaryPreparedThinLoopWithWork (binaryEncodeArcs code active) (binaryEncodeArcs code keys) base ceiling
      (code source) (code target) n supply fuel cells).1 =
      steinerThinPreparedLoadLoop active keys ceiling source target supply fuel cells := by
  induction fuel generalizing cells with
  | zero => rfl
  | succ fuel ih =>
    let A := binaryEncodeArcs code active
    let K := binaryEncodeArcs code keys
    let first := binaryPreparedThinCutWithWork A K base ceiling cells (code source) (code target) n supply
    have same := steinerThinPreparedLoadStep_binary active keys cells base ceiling source target supply code width
      size numeric bounded
    change first.1.map (fun cut => (bumpBinaryThinCutWithWork base cells cut).1) = _ at same
    rw [binaryPreparedThinLoopWithWork,steinerThinPreparedLoadLoop]
    change (match first.1 with
      | none => ((cells,0),first.2+4)
      | some cut =>
        let update := bumpBinaryThinCutWithWork base cells cut
        let tail := binaryPreparedThinLoopWithWork A K base ceiling (code source) (code target) n supply fuel update.1
        ((tail.1.1,tail.1.2+1),first.2+update.2+tail.2+8)).1 = _
    cases cut : first.1 with
    | none =>
      rw [cut] at same
      rw [← same]
      rfl
    | some cut =>
      rw [cut] at same
      rw [← same]
      exact congrArg (fun out : List (List Bool) × ℕ => (out.1,out.2+1)) (ih _)

/-- The loop has the reference thin loads and update count on a feasible demand. -/
theorem steinerThinPreparedLoadLoop_refines {n labels width : ℕ}
    (G : Arcs (Fin n)) (demand : Fin n × Fin n) (reachable : Reach G demand.1 demand.2)
    (active keys : List (Fin n × Fin n)) (interval : active.toFinset = intervalArcs G demand)
    (simple : active.Nodup) (complete : ∀ e, e ∈ keys)
    (code : Fin n → List Bool) (numeric : ∀ v, binaryWordValue (code v) = v.val)
    (bounded : ∀ v, (code v).length ≤ labels) (base ceiling : List Bool)
    (size : binaryWordValue base = n) (supply : binaryWordValue ceiling = G.card)
    (widthFits : G.card.log2+1 < 2^width)
    (fuel : ℕ) (table : FinThinLoadTable n) (cells : List (List Bool))
    (encoded : EncodesThinLoadTable table cells width)
    (invariant : ∀ e ∈ G, table.read e ≤ G.card.log2+1) :
    let out := steinerThinPreparedLoadLoop active keys ceiling demand.1 demand.2 G.card fuel cells
    let ref := thinCoverLoop G demand fuel table.read
    ∃ ending : FinThinLoadTable n, EncodesThinLoadTable ending out.1 width ∧
      ending.read = ref.1 ∧ out.2 = ref.2 ∧ (∀ e ∈ G, ending.read e ≤ G.card.log2+1) := by
  obtain ⟨ending,encodedEnd,sameLoads,sameCount,boundedEnd,_⟩ :=
    binaryPreparedThinLoopWithWork_refines G demand reachable active keys interval simple complete
      code numeric bounded base ceiling size supply widthFits fuel table cells encoded invariant
  have exactLoop := steinerThinPreparedLoadLoop_binary active keys cells base ceiling demand.1 demand.2 G.card fuel
    code labels size numeric bounded
  rw [exactLoop] at encodedEnd sameCount
  exact ⟨ending,encodedEnd,sameLoads,sameCount,boundedEnd⟩

private abbrev PreparedLoopSymbol := SteinerGraphSeedStartSymbol
private def preparedLoopTally : PreparedLoopSymbol := steinerGraphSeedWordSymbol (some true)
private def preparedLoopEnd : PreparedLoopSymbol := steinerGraphSeedWordSymbol none
private def preparedLoopFactorEnd : PreparedLoopSymbol := steinerGraphSeedWordSymbol (some false)
private def preparedLoopMark : PreparedLoopSymbol := Sum.inl ()
private def preparedLoopStepDivider : PreparedLoopSymbol := steinerGraphSeedEarlyDivider
private def preparedLoopDivider : PreparedLoopSymbol := Sum.inr (Sum.inl true)
private abbrev preparedLoopTallies (n : ℕ) : List PreparedLoopSymbol := List.replicate n preparedLoopTally
private def preparedLoopKey (n : ℕ) : List PreparedLoopSymbol := preparedLoopTallies n++[preparedLoopEnd]
private def preparedLoopFactor (n : ℕ) : List PreparedLoopSymbol := preparedLoopTallies n++[preparedLoopFactorEnd]
private def preparedLoopTable (cells : List (List Bool)) : List PreparedLoopSymbol :=
  (encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol

private def preparedLoopPrefix {n : ℕ} (active keys : List (Fin n × Fin n)) (source target : Fin n)
    (supply : ℕ) : List PreparedLoopSymbol :=
  preparedLoopKey source.val++(encodeSteinerUnaryCutRowStream active++preparedLoopMark::
    (preparedLoopKey supply++(preparedLoopKey target.val++preparedLoopStepDivider::
      (preparedLoopKey n++(encodeSteinerUnaryCutRowStream keys++preparedLoopMark::
        (encodeSteinerUnaryCutRowStream active++preparedLoopMark::preparedLoopFactor n))))))

private def preparedLoopSuffix (ceiling : List Bool) : List PreparedLoopSymbol :=
  preparedLoopMark::ceiling.map (steinerGraphSeedWordSymbol ∘ some)

/-- Keep the base, static separator prefix and suffix, and current load table in separate fields. -/
def encodeSteinerUnaryThinPreparedLoadLoop {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply fuel : ℕ) : List PreparedLoopSymbol :=
  preparedLoopKey fuel++(preparedLoopFactor n++(preparedLoopPrefix active keys source target supply++preparedLoopDivider::
    (preparedLoopTable cells++preparedLoopDivider::preparedLoopSuffix ceiling)))

/-- The unary update count precedes the full binary table. -/
def encodeSteinerUnaryThinPreparedLoadLoopResult (cells : List (List Bool)) (updates : ℕ) : List PreparedLoopSymbol :=
  preparedLoopKey updates++preparedLoopTable cells

def steinerUnaryThinPreparedLoadLoopAnswer {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply fuel : ℕ) : List PreparedLoopSymbol :=
  let answer := steinerThinPreparedLoadLoop active keys ceiling source target supply fuel cells
  encodeSteinerUnaryThinPreparedLoadLoopResult answer.1 answer.2

private theorem preparedLoopStepFrame {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply : ℕ) :
    encodeSteinerUnaryThinPreparedLoadStep active keys cells ceiling source target supply =
      preparedLoopFactor n++(preparedLoopTable cells++preparedLoopStepDivider::
        (preparedLoopPrefix active keys source target supply++(preparedLoopTable cells++preparedLoopSuffix ceiling))) := by
  let A := encodeSteinerUnaryCutRowStream active
  let K := encodeSteinerUnaryCutRowStream keys
  let B := preparedLoopFactor n
  let T := preparedLoopTable cells
  let D := preparedLoopStepDivider
  let R := preparedLoopSuffix ceiling
  let s := preparedLoopKey source.val
  let t := preparedLoopKey target.val
  let b := preparedLoopKey supply
  let h := preparedLoopKey n
  let m := preparedLoopMark
  change B++(T++D::((s++(A++m::(b++t)))++D::
    ((h++[])++(K++m::(A++m::(preparedLoopTallies n++preparedLoopFactorEnd::(T++R))))))) =
    B++(T++D::((s++(A++m::(b++(t++D::(h++(K++m::(A++m::B)))))))++(T++R)))
  simp only [B,preparedLoopFactor,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]

private theorem preparedLoopPrefixSafe {n : ℕ} (active keys : List (Fin n × Fin n)) (source target : Fin n) (supply : ℕ) :
    ∀ s ∈ preparedLoopPrefix active keys source target supply, s ≠ preparedLoopDivider := by
  intro s present same
  subst s
  simp [preparedLoopPrefix,preparedLoopKey,preparedLoopFactor,preparedLoopTallies,preparedLoopTally,preparedLoopEnd,
    preparedLoopMark,preparedLoopFactorEnd,preparedLoopStepDivider,preparedLoopDivider,steinerGraphSeedEarlyDivider,
    encodeSteinerUnaryCutRowStream,steinerGraphSeedWordSymbol,List.mem_map] at present

private theorem preparedLoopTableSafe (cells : List (List Bool)) :
    ∀ s ∈ preparedLoopTable cells, s ≠ preparedLoopDivider := by
  intro s present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private abbrev PreparedLoopChild := steinerUnaryThinPreparedLoadStepMachine
private instance : Fintype PreparedLoopChild.Λ := PreparedLoopChild.ΛFin
private instance : Fintype PreparedLoopChild.σ := PreparedLoopChild.σFin

private inductive PreparedLoopCopy where
  | suffix | innerTable | before | outerTable | base
  deriving DecidableEq

private instance : Fintype PreparedLoopCopy where
  elems := {.suffix,.innerTable,.before,.outerTable,.base}
  complete := by intro part; cases part <;> simp

private inductive PreparedLoopMove where
  | saveSuffix | copy (part : PreparedLoopCopy) | restore (part : PreparedLoopCopy)
  | dropTable | saveUpdated | dropFuel | dropBase | dropPrefix | dropSuffix | returnTable | returnCount
  deriving DecidableEq

private instance : Fintype PreparedLoopMove where
  elems := {.saveSuffix,.dropTable,.saveUpdated,.dropFuel,.dropBase,.dropPrefix,.dropSuffix,.returnTable,.returnCount} ∪
    (Finset.univ.image PreparedLoopMove.copy) ∪ (Finset.univ.image PreparedLoopMove.restore)
  complete := by intro part; cases part <;> simp

private inductive PreparedLoopField where
  | fuel | base | before | table
  deriving DecidableEq

private instance : Fintype PreparedLoopField where
  elems := {.fuel,.base,.before,.table}
  complete := by intro field; cases field <;> simp

private inductive PreparedLoopLabel where
  | field (field : PreparedLoopField) | move (part : PreparedLoopMove)
  | checkFuel | inspect | feedDivider | countDivider
  | child (label : PreparedLoopChild.Λ)
  deriving Fintype

private inductive PreparedLoopPort where
  | live | answer | fuel | base | before | table | suffix | copy | count
  deriving DecidableEq

private def preparedLoopSlot : PreparedLoopPort → Fin 60
  | .live => 0
  | .answer => 3
  | .fuel => 53
  | .base => 54
  | .before => 55
  | .table => 56
  | .suffix => 57
  | .copy => 58
  | .count => 59

private abbrev PreparedLoopRegister := Option PreparedLoopSymbol × PreparedLoopChild.σ
private abbrev PreparedLoopCode := StackMachineTag.Program (Fin 60) PreparedLoopSymbol PreparedLoopLabel PreparedLoopRegister

private def preparedLoopInitial : PreparedLoopRegister := (none,PreparedLoopChild.initialState)
private def preparedLoopNext (label : PreparedLoopLabel) : PreparedLoopCode := load (fun _ => preparedLoopInitial) (goto fun _ => label)
private def preparedLoopStop : PreparedLoopCode := load (fun _ => preparedLoopInitial) halt
private def preparedLoopPop (port : PreparedLoopPort) (rest : PreparedLoopCode) : PreparedLoopCode :=
  pop (preparedLoopSlot port) (fun _ s => (s,PreparedLoopChild.initialState)) rest
private def preparedLoopKeep (ports : List PreparedLoopPort) (rest : PreparedLoopCode) : PreparedLoopCode :=
  ports.foldr (fun port code => push (preparedLoopSlot port) (fun r => r.1.getD preparedLoopDivider) code) rest

private def preparedLoopChildStart : PreparedLoopLabel := .child PreparedLoopChild.main

private def preparedLoopFieldMore : PreparedLoopField → List PreparedLoopPort
  | .fuel => [.fuel]
  | .base => [.base]
  | .before => [.before]
  | .table => [.table]

private def preparedLoopFieldEnd : PreparedLoopField → List PreparedLoopPort
  | .base => [.base]
  | _ => []

private def preparedLoopFieldToken : PreparedLoopField → PreparedLoopSymbol
  | .fuel => preparedLoopEnd
  | .base => preparedLoopFactorEnd
  | .before | .table => preparedLoopDivider

private def preparedLoopFieldAfter : PreparedLoopField → PreparedLoopLabel
  | .fuel => .field .base
  | .base => .field .before
  | .before => .field .table
  | .table => .move .saveSuffix

private def preparedLoopCopyPort : PreparedLoopCopy → PreparedLoopPort
  | .suffix => .suffix
  | .innerTable | .outerTable => .table
  | .before => .before
  | .base => .base

private def preparedLoopSource : PreparedLoopMove → PreparedLoopPort
  | .saveSuffix => .live
  | .copy part => preparedLoopCopyPort part
  | .restore _ => .copy
  | .dropTable | .returnTable => .table
  | .saveUpdated => .answer
  | .dropFuel => .fuel
  | .dropBase => .base
  | .dropPrefix => .before
  | .dropSuffix => .suffix
  | .returnCount => .count

private def preparedLoopDestination : PreparedLoopMove → List PreparedLoopPort
  | .saveSuffix => [.suffix]
  | .copy _ => [.live,.copy]
  | .restore part => [preparedLoopCopyPort part]
  | .saveUpdated => [.table]
  | .returnTable | .returnCount => [.answer]
  | .dropTable | .dropFuel | .dropBase | .dropPrefix | .dropSuffix => []

private def preparedLoopAfter : PreparedLoopMove → Option PreparedLoopLabel
  | .saveSuffix | .saveUpdated => some .checkFuel
  | .copy part => some (.move (.restore part))
  | .restore .suffix => some (.move (.copy .innerTable))
  | .restore .innerTable => some (.move (.copy .before))
  | .restore .before => some .feedDivider
  | .restore .outerTable => some (.move (.copy .base))
  | .restore .base => some preparedLoopChildStart
  | .dropTable => some (.move .saveUpdated)
  | .dropFuel => some (.move .dropBase)
  | .dropBase => some (.move .dropPrefix)
  | .dropPrefix => some (.move .dropSuffix)
  | .dropSuffix => some (.move .returnTable)
  | .returnTable => some .countDivider
  | .returnCount => none

private def preparedLoopChildTag :
    StackMachineTag PreparedLoopSymbol PreparedLoopSymbol PreparedLoopChild.Λ PreparedLoopLabel
      PreparedLoopChild.σ PreparedLoopRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def preparedLoopChildSlots : Fin 53 ↪ Fin 60 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 60 → ℕ) same)

private def preparedLoopChildCode : PreparedLoopLabel →
    StackMachineTag.Program (Fin 53) PreparedLoopSymbol PreparedLoopLabel PreparedLoopRegister
  | .child label => preparedLoopChildTag.returningStatement .inspect (PreparedLoopChild.m label)
  | _ => halt

private def preparedLoopProgram : PreparedLoopLabel → PreparedLoopCode
  | .field field => preparedLoopPop .live <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some (preparedLoopFieldToken field)))
          (preparedLoopKeep (preparedLoopFieldEnd field) (preparedLoopNext (preparedLoopFieldAfter field)))
          (preparedLoopKeep (preparedLoopFieldMore field) (preparedLoopNext (.field field))))
        preparedLoopStop
  | .move part => preparedLoopPop (preparedLoopSource part) <|
      branch (fun r => r.1.isSome)
        (preparedLoopKeep (preparedLoopDestination part) (preparedLoopNext (.move part)))
        ((preparedLoopAfter part).elim preparedLoopStop preparedLoopNext)
  | .checkFuel => preparedLoopPop .fuel <| branch (fun r => r.1.isSome)
      (preparedLoopNext (.move (.copy .suffix))) (preparedLoopNext (.move .dropFuel))
  | .inspect => preparedLoopPop .answer <| branch (fun r => r.1.isSome)
      (push (preparedLoopSlot .count) (fun _ => preparedLoopTally) (preparedLoopNext (.move .dropTable)))
      (preparedLoopNext (.move .dropFuel))
  | .feedDivider => push (preparedLoopSlot .live) (fun _ => preparedLoopStepDivider) (preparedLoopNext (.move (.copy .outerTable)))
  | .countDivider => push (preparedLoopSlot .answer) (fun _ => preparedLoopEnd) (preparedLoopNext (.move .returnCount))
  | .child label => StackIndexEmbedding.statement preparedLoopChildSlots (preparedLoopChildCode (.child label))

/-- Repeat the native step with the current table and the same prepared demand. -/
abbrev steinerUnaryThinPreparedLoadLoopMachine : FinTM2 where
  K := Fin 60
  k₀ := 0
  k₁ := 3
  Γ _ := PreparedLoopSymbol
  Λ := PreparedLoopLabel
  main := .field .fuel
  σ := PreparedLoopRegister
  initialState := preparedLoopInitial
  m := preparedLoopProgram

@[ext]
private structure PreparedLoopWords where
  live : List PreparedLoopSymbol := []
  answer : List PreparedLoopSymbol := []
  fuel : List PreparedLoopSymbol := []
  base : List PreparedLoopSymbol := []
  before : List PreparedLoopSymbol := []
  table : List PreparedLoopSymbol := []
  suffix : List PreparedLoopSymbol := []
  copy : List PreparedLoopSymbol := []
  count : List PreparedLoopSymbol := []

private def preparedLoopGet (words : PreparedLoopWords) : PreparedLoopPort → List PreparedLoopSymbol
  | .live => words.live
  | .answer => words.answer
  | .fuel => words.fuel
  | .base => words.base
  | .before => words.before
  | .table => words.table
  | .suffix => words.suffix
  | .copy => words.copy
  | .count => words.count

private def preparedLoopPut (words : PreparedLoopWords) (port : PreparedLoopPort)
    (word : List PreparedLoopSymbol) : PreparedLoopWords :=
  match port with
  | .live => {words with live := word}
  | .answer => {words with answer := word}
  | .fuel => {words with fuel := word}
  | .base => {words with base := word}
  | .before => {words with before := word}
  | .table => {words with table := word}
  | .suffix => {words with suffix := word}
  | .copy => {words with copy := word}
  | .count => {words with count := word}

private def preparedLoopTapes (words : PreparedLoopWords) (i : Fin 60) : List PreparedLoopSymbol :=
  if i = 0 then words.live else if i = 3 then words.answer else if i = 53 then words.fuel
  else if i = 54 then words.base else if i = 55 then words.before else if i = 56 then words.table
  else if i = 57 then words.suffix else if i = 58 then words.copy else if i = 59 then words.count else []

private def preparedLoopCfg (label : Option PreparedLoopLabel) (words : PreparedLoopWords) : steinerUnaryThinPreparedLoadLoopMachine.Cfg :=
  ⟨label,preparedLoopInitial,preparedLoopTapes words⟩

private abbrev PreparedLoopRun (a b : steinerUnaryThinPreparedLoadLoopMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinPreparedLoadLoopMachine.step a (some b) time

private def preparedLoopOne {a b : steinerUnaryThinPreparedLoadLoopMachine.Cfg}
    (step : steinerUnaryThinPreparedLoadLoopMachine.step a = some b) : PreparedLoopRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def preparedLoopThen {a b c : steinerUnaryThinPreparedLoadLoopMachine.Cfg} {x y : ℕ}
    (first : PreparedLoopRun a b x) (second : PreparedLoopRun b c y) : PreparedLoopRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def preparedLoopWithin {a b : steinerUnaryThinPreparedLoadLoopMachine.Cfg} {x y : ℕ}
    (run : PreparedLoopRun a b x) (fits : x ≤ y) : PreparedLoopRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem preparedLoopTapeRead (words : PreparedLoopWords) (port : PreparedLoopPort) :
    preparedLoopTapes words (preparedLoopSlot port) = preparedLoopGet words port := by
  cases port <;> rfl

private theorem preparedLoopTapeWrite (words : PreparedLoopWords) (port : PreparedLoopPort) (data : List PreparedLoopSymbol) :
    Function.update (preparedLoopTapes words) (preparedLoopSlot port) data =
      preparedLoopTapes (preparedLoopPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem preparedLoopGetPut (words : PreparedLoopWords) (port read : PreparedLoopPort) (data : List PreparedLoopSymbol) :
    preparedLoopGet (preparedLoopPut words port data) read = if read = port then data else preparedLoopGet words read := by
  cases port <;> cases read <;> rfl

private theorem preparedLoopPutPut (words : PreparedLoopWords) (port : PreparedLoopPort)
    (first second : List PreparedLoopSymbol) :
    preparedLoopPut (preparedLoopPut words port first) port second = preparedLoopPut words port second := by
  cases port <;> rfl

private theorem preparedLoopWordsEq {a b : PreparedLoopWords} (equal : ∀ port, preparedLoopGet a port = preparedLoopGet b port) :
    a = b :=
  PreparedLoopWords.ext
    (equal .live) (equal .answer) (equal .fuel) (equal .base) (equal .before) (equal .table) (equal .suffix) (equal .copy) (equal .count)

private def preparedLoopPrepend (ports : List PreparedLoopPort) (data : List PreparedLoopSymbol)
    (words : PreparedLoopWords) : PreparedLoopWords :=
  ports.foldl (fun ws port => preparedLoopPut ws port (data++preparedLoopGet ws port)) words

private theorem preparedLoopPrependRead (ports : List PreparedLoopPort) (unique : ports.Nodup)
    (data : List PreparedLoopSymbol) (words : PreparedLoopWords) (port : PreparedLoopPort) :
    preparedLoopGet (preparedLoopPrepend ports data words) port =
      if port ∈ ports then data++preparedLoopGet words port else preparedLoopGet words port := by
  induction ports generalizing words with
  | nil => simp [preparedLoopPrepend]
  | cons first rest ih =>
    let next := preparedLoopPut words first (data++preparedLoopGet words first)
    have separate := List.nodup_cons.mp unique
    change preparedLoopGet (preparedLoopPrepend rest data next) port =
      if port ∈ first::rest then data++preparedLoopGet words port else preparedLoopGet words port
    rw [ih separate.2,preparedLoopGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem preparedLoopPrependEmpty (ports : List PreparedLoopPort) (unique : ports.Nodup) (words : PreparedLoopWords) :
    preparedLoopPrepend ports [] words = words := by
  apply preparedLoopWordsEq
  intro port
  simp only [preparedLoopPrependRead ports unique,List.nil_append,ite_self]

private theorem preparedLoopPrependAppend (ports : List PreparedLoopPort) (unique : ports.Nodup)
    (first second : List PreparedLoopSymbol) (words : PreparedLoopWords) :
    preparedLoopPrepend ports first (preparedLoopPrepend ports second words) = preparedLoopPrepend ports (first++second) words := by
  apply preparedLoopWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [preparedLoopPrependRead ports unique,present,List.append_assoc]

private theorem preparedLoopPrependWrite (ports : List PreparedLoopPort) (unique : ports.Nodup)
    (part : PreparedLoopPort) (apart : part ∉ ports) (prefixWord data : List PreparedLoopSymbol) (words : PreparedLoopWords) :
    preparedLoopPrepend ports prefixWord (preparedLoopPut words part data) =
      preparedLoopPut (preparedLoopPrepend ports prefixWord words) part data := by
  apply preparedLoopWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [preparedLoopPrependRead ports unique,preparedLoopGetPut,apart]
  · simp [preparedLoopPrependRead ports unique,preparedLoopGetPut,same]

private theorem preparedLoopKeepStepAux (ports : List PreparedLoopPort) (symbol : PreparedLoopSymbol)
    (rest : PreparedLoopCode) (words : PreparedLoopWords) :
    TM2.stepAux (preparedLoopKeep ports rest)
        (some symbol,PreparedLoopChild.initialState)
        (preparedLoopTapes words) =
      TM2.stepAux rest
        (some symbol,PreparedLoopChild.initialState)
        (preparedLoopTapes (preparedLoopPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (preparedLoopKeep ports rest) _ (Function.update (preparedLoopTapes words) (preparedLoopSlot port)
        (symbol::preparedLoopTapes words (preparedLoopSlot port))) = _
    rw [preparedLoopTapeRead,preparedLoopTapeWrite]
    exact ih _

private theorem preparedLoopMoveUnique (part : PreparedLoopMove) : (preparedLoopDestination part).Nodup := by
  cases part <;> first | decide | (rename_i phase; cases phase <;> decide)

private theorem preparedLoopMoveApart (part : PreparedLoopMove) : preparedLoopSource part ∉ preparedLoopDestination part := by
  cases part <;> first | decide | (rename_i phase; cases phase <;> decide)

private theorem preparedLoopMoveOne (part : PreparedLoopMove) (symbol : PreparedLoopSymbol) (tail : List PreparedLoopSymbol)
    (words : PreparedLoopWords) :
    steinerUnaryThinPreparedLoadLoopMachine.step
      (preparedLoopCfg (some (.move part)) (preparedLoopPut words (preparedLoopSource part) (symbol::tail))) =
      some (preparedLoopCfg (some (.move part))
        (preparedLoopPut (preparedLoopPrepend (preparedLoopDestination part) [symbol] words) (preparedLoopSource part) tail)) := by
  change some (TM2.stepAux (preparedLoopProgram (.move part)) preparedLoopInitial
    (preparedLoopTapes (preparedLoopPut words (preparedLoopSource part) (symbol::tail)))) = _
  simp only [preparedLoopProgram,preparedLoopPop,TM2.stepAux,preparedLoopTapeRead,preparedLoopGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,preparedLoopTapeWrite,preparedLoopPutPut]
  rw [preparedLoopKeepStepAux,preparedLoopPrependWrite _ (preparedLoopMoveUnique part) _ (preparedLoopMoveApart part)]
  rfl

private theorem preparedLoopMoveLast (part : PreparedLoopMove) (words : PreparedLoopWords) :
    steinerUnaryThinPreparedLoadLoopMachine.step
      (preparedLoopCfg (some (.move part)) (preparedLoopPut words (preparedLoopSource part) [])) =
      some (preparedLoopCfg (preparedLoopAfter part) (preparedLoopPut words (preparedLoopSource part) [])) := by
  change some (TM2.stepAux (preparedLoopProgram (.move part)) preparedLoopInitial
    (preparedLoopTapes (preparedLoopPut words (preparedLoopSource part) []))) = _
  simp only [preparedLoopProgram,preparedLoopPop,TM2.stepAux,preparedLoopTapeRead,preparedLoopGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,preparedLoopTapeWrite,preparedLoopPutPut]
  cases preparedLoopAfter part <;> rfl

private def preparedLoopMove (part : PreparedLoopMove) (word : List PreparedLoopSymbol) (words : PreparedLoopWords) :
    PreparedLoopRun (preparedLoopCfg (some (.move part)) (preparedLoopPut words (preparedLoopSource part) word))
      (preparedLoopCfg (preparedLoopAfter part) (preparedLoopPut
        (preparedLoopPrepend (preparedLoopDestination part) word.reverse words) (preparedLoopSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,preparedLoopPrependEmpty _ (preparedLoopMoveUnique part)]
    exact preparedLoopOne (preparedLoopMoveLast part words)
  | cons symbol word ih =>
    have first := preparedLoopOne (preparedLoopMoveOne part symbol word words)
    have all := preparedLoopThen first (ih (preparedLoopPrepend (preparedLoopDestination part) [symbol] words))
    rw [preparedLoopPrependAppend _ (preparedLoopMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem preparedLoopMoreUnique (field : PreparedLoopField) : (preparedLoopFieldMore field).Nodup := by
  cases field <;> decide

private theorem preparedLoopEndUnique (field : PreparedLoopField) : (preparedLoopFieldEnd field).Nodup := by
  cases field <;> decide

private theorem preparedLoopMoreApart (field : PreparedLoopField) : .live ∉ preparedLoopFieldMore field := by
  cases field <;> decide

private theorem preparedLoopEndApart (field : PreparedLoopField) : .live ∉ preparedLoopFieldEnd field := by
  cases field <;> decide

private theorem preparedLoopReadOne (field : PreparedLoopField) (symbol : PreparedLoopSymbol) (remaining : List PreparedLoopSymbol)
    (words : PreparedLoopWords) (different : symbol ≠ preparedLoopFieldToken field) :
    steinerUnaryThinPreparedLoadLoopMachine.step
      (preparedLoopCfg (some (.field field)) (preparedLoopPut words .live (symbol::remaining))) =
      some (preparedLoopCfg (some (.field field))
        (preparedLoopPut (preparedLoopPrepend (preparedLoopFieldMore field) [symbol] words) .live remaining)) := by
  change some (TM2.stepAux (preparedLoopProgram (.field field)) preparedLoopInitial (preparedLoopTapes
    (preparedLoopPut words .live (symbol::remaining)))) = _
  simp only [preparedLoopProgram,preparedLoopPop,TM2.stepAux,preparedLoopTapeRead,preparedLoopGetPut,ite_true,preparedLoopTapeWrite,
    preparedLoopPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
    Option.some.injEq,different,decide_false,Bool.cond_false]
  rw [preparedLoopKeepStepAux,preparedLoopPrependWrite _ (preparedLoopMoreUnique field) _ (preparedLoopMoreApart field)]
  rfl

private theorem preparedLoopReadLast (field : PreparedLoopField) (remaining : List PreparedLoopSymbol) (words : PreparedLoopWords) :
    steinerUnaryThinPreparedLoadLoopMachine.step (preparedLoopCfg (some (.field field))
      (preparedLoopPut words .live (preparedLoopFieldToken field::remaining))) =
      some (preparedLoopCfg (some (preparedLoopFieldAfter field))
        (preparedLoopPut (preparedLoopPrepend (preparedLoopFieldEnd field) [preparedLoopFieldToken field] words)
          .live remaining)) := by
  change some (TM2.stepAux (preparedLoopProgram (.field field)) preparedLoopInitial (preparedLoopTapes
    (preparedLoopPut words .live (preparedLoopFieldToken field::remaining)))) = _
  simp only [preparedLoopProgram,preparedLoopPop,TM2.stepAux,preparedLoopTapeRead,preparedLoopGetPut,ite_true,preparedLoopTapeWrite,
    preparedLoopPutPut,List.head?_cons,List.tail_cons,Option.isSome_some,decide_true,Bool.cond_true]
  rw [preparedLoopKeepStepAux,preparedLoopPrependWrite _ (preparedLoopEndUnique field) _ (preparedLoopEndApart field)]
  rfl

private def preparedLoopScan (field : PreparedLoopField) (data remaining : List PreparedLoopSymbol) (words : PreparedLoopWords)
    (noEnd : ∀ s ∈ data, s ≠ preparedLoopFieldToken field) :
    PreparedLoopRun (preparedLoopCfg (some (.field field))
        (preparedLoopPut words .live (data++preparedLoopFieldToken field::remaining)))
      (preparedLoopCfg (some (preparedLoopFieldAfter field)) (preparedLoopPut
        (preparedLoopPrepend (preparedLoopFieldEnd field) [preparedLoopFieldToken field]
          (preparedLoopPrepend (preparedLoopFieldMore field) data.reverse words)) .live remaining))
      (data.length+1) := by
  induction data generalizing words with
  | nil =>
    rw [List.reverse_nil,preparedLoopPrependEmpty _ (preparedLoopMoreUnique field)]
    exact preparedLoopOne (preparedLoopReadLast field remaining words)
  | cons symbol data ih =>
    have one := preparedLoopOne (preparedLoopReadOne field symbol (data++preparedLoopFieldToken field::remaining) words
      (noEnd symbol List.mem_cons_self))
    have tail := ih (preparedLoopPrepend (preparedLoopFieldMore field) [symbol] words)
      (fun other present => noEnd other (List.mem_cons_of_mem _ present))
    have all := preparedLoopThen one tail
    rw [preparedLoopPrependAppend _ (preparedLoopMoreUnique field)] at all
    simpa only [List.reverse_cons,List.length_cons,List.cons_append,Nat.add_comm] using all

private theorem preparedLoopInit (word : List PreparedLoopSymbol) :
    initList steinerUnaryThinPreparedLoadLoopMachine word = preparedLoopCfg (some (.field .fuel)) {live := word} := by
  apply congrArg (fun stk : Fin 60 → List PreparedLoopSymbol =>
    (⟨some (.field .fuel),preparedLoopInitial,stk⟩ : steinerUnaryThinPreparedLoadLoopMachine.Cfg))
  funext i
  simp [steinerUnaryThinPreparedLoadLoopMachine,preparedLoopTapes]

private theorem preparedLoopHalt (word : List PreparedLoopSymbol) :
    haltList steinerUnaryThinPreparedLoadLoopMachine word = preparedLoopCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 60 → List PreparedLoopSymbol =>
    (⟨none,preparedLoopInitial,stk⟩ : steinerUnaryThinPreparedLoadLoopMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def preparedLoopHeld (fuel count : ℕ) (base before table suffix : List PreparedLoopSymbol) : PreparedLoopWords :=
  { fuel := preparedLoopTallies fuel, count := preparedLoopTallies count, base := base.reverse
    before := before.reverse, table := table.reverse, suffix := suffix.reverse }

private def preparedLoopReady (fuel count : ℕ) (base before table suffix : List PreparedLoopSymbol) :
    steinerUnaryThinPreparedLoadLoopMachine.Cfg :=
  preparedLoopCfg (some .checkFuel) (preparedLoopHeld fuel count base before table suffix)

private theorem preparedLoopTallySafe (c : PreparedLoopSymbol) (different : preparedLoopTally ≠ c) (n : ℕ)
    (s : PreparedLoopSymbol) (present : s ∈ preparedLoopTallies n) : s ≠ c := by
  rwa [List.eq_of_mem_replicate present]

private theorem preparedLoopTalliesReverse (n : ℕ) : (preparedLoopTallies n).reverse = preparedLoopTallies n := by
  simp only [preparedLoopTallies,List.reverse_replicate]

private def preparedLoopPrepare (fuel n : ℕ) (before table suffix : List PreparedLoopSymbol)
    (prefixSafe : ∀ s ∈ before, s ≠ preparedLoopDivider) (tableSafe : ∀ s ∈ table, s ≠ preparedLoopDivider) :
    let input := preparedLoopKey fuel++(preparedLoopFactor n++(before++preparedLoopDivider::
      (table++preparedLoopDivider::suffix)))
    PreparedLoopRun (initList steinerUnaryThinPreparedLoadLoopMachine input)
      (preparedLoopReady fuel 0 (preparedLoopFactor n) before table suffix) (input.length+1) := by
  intro input
  let F := preparedLoopTallies fuel
  let B := preparedLoopTallies n
  let rest := before++preparedLoopDivider::(table++preparedLoopDivider::suffix)
  let reverseBase := (preparedLoopFactor n).reverse
  have readFuel := preparedLoopScan .fuel F (preparedLoopFactor n++rest) {}
    (preparedLoopTallySafe preparedLoopEnd (by decide) fuel)
  have readBase := preparedLoopScan .base B rest {fuel := F}
    (preparedLoopTallySafe preparedLoopFactorEnd (by decide) n)
  let held : PreparedLoopWords := {fuel := F,base := reverseBase}
  have readPrefix := preparedLoopScan .before before (table++preparedLoopDivider::suffix) held prefixSafe
  have readTable := preparedLoopScan .table table suffix {held with before := before.reverse} tableSafe
  have park := preparedLoopMove .saveSuffix suffix {held with before := before.reverse,table := table.reverse}
  have reverseShape : reverseBase = preparedLoopFactorEnd::B.reverse := by
    simp only [reverseBase,preparedLoopFactor,B,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append]
  simp only [preparedLoopFieldToken,preparedLoopFieldMore,preparedLoopFieldEnd,preparedLoopFieldAfter,
    preparedLoopPut,preparedLoopGet,preparedLoopPrepend,held,List.foldl_cons,List.foldl_nil,List.append_nil,List.singleton_append]
    at readFuel readBase readPrefix readTable
  simp only [preparedLoopSource,preparedLoopDestination,preparedLoopAfter,preparedLoopPut,preparedLoopGet,
    preparedLoopPrepend,held,List.foldl_cons,List.foldl_nil,List.append_nil] at park
  rw [show F.reverse = F from preparedLoopTalliesReverse fuel] at readFuel
  rw [← reverseShape] at readBase
  have baseFrame : preparedLoopFactor n++rest = B++preparedLoopFactorEnd::rest := by
    simp only [preparedLoopFactor,B,List.append_assoc,List.singleton_append]
  rw [baseFrame] at readFuel
  have shape : input = F++preparedLoopEnd::(B++preparedLoopFactorEnd::rest) := by
    simp only [input,preparedLoopKey,F,List.append_assoc,List.singleton_append]
    exact congrArg (fun tail => preparedLoopTallies fuel++preparedLoopEnd::tail) baseFrame
  rw [preparedLoopInit,shape]
  have readHeaders := preparedLoopThen readFuel readBase
  have readState := preparedLoopThen readPrefix readTable
  apply preparedLoopWithin (preparedLoopThen (preparedLoopThen readHeaders readState) park)
  simp only [rest,List.length_append,List.length_cons]
  omega

private def preparedLoopCopyFrame (part : PreparedLoopCopy) (word : List PreparedLoopSymbol)
    (words : PreparedLoopWords) (clear : words.copy = []) :
    PreparedLoopRun (preparedLoopCfg (some (.move (.copy part)))
        (preparedLoopPut words (preparedLoopCopyPort part) word.reverse))
      (preparedLoopCfg (preparedLoopAfter (.restore part))
        (preparedLoopPut {words with live := word++words.live} (preparedLoopCopyPort part) word.reverse)) (2*word.length+2) := by
  let fed := {words with live := word++words.live}
  have send := preparedLoopMove (.copy part) word.reverse words
  have restore := preparedLoopMove (.restore part) word (preparedLoopPut fed (preparedLoopCopyPort part) [])
  cases part <;>
    simp only [preparedLoopSource,preparedLoopDestination,preparedLoopAfter,preparedLoopCopyPort,
      preparedLoopPut,preparedLoopGet,preparedLoopPrepend,fed,List.foldl_cons,List.foldl_nil,
      clear,List.append_nil,List.reverse_reverse,List.length_reverse] at send restore ⊢
  all_goals exact preparedLoopWithin (preparedLoopThen send restore) (by omega)

private theorem preparedLoopCheckSome (fuel count : ℕ) (base before table suffix : List PreparedLoopSymbol) :
    steinerUnaryThinPreparedLoadLoopMachine.step (preparedLoopReady (fuel+1) count base before table suffix) =
      some (preparedLoopCfg (some (.move (.copy .suffix))) (preparedLoopHeld fuel count base before table suffix)) := by
  change some (⟨some (.move (.copy .suffix)),preparedLoopInitial,Function.update
    (preparedLoopTapes (preparedLoopHeld (fuel+1) count base before table suffix))
    (preparedLoopSlot .fuel) (preparedLoopTallies fuel)⟩ : steinerUnaryThinPreparedLoadLoopMachine.Cfg) = _
  rw [preparedLoopTapeWrite]
  rfl

private theorem preparedLoopCheckNone (count : ℕ) (base before table suffix : List PreparedLoopSymbol) :
    steinerUnaryThinPreparedLoadLoopMachine.step (preparedLoopReady 0 count base before table suffix) =
      some (preparedLoopCfg (some (.move .dropFuel)) (preparedLoopHeld 0 count base before table suffix)) := by
  change some (⟨some (.move .dropFuel),preparedLoopInitial,Function.update
    (preparedLoopTapes (preparedLoopHeld 0 count base before table suffix))
    (preparedLoopSlot .fuel) []⟩ : steinerUnaryThinPreparedLoadLoopMachine.Cfg) = _
  rw [preparedLoopTapeWrite]
  rfl

private theorem preparedLoopDividerStep (words : PreparedLoopWords) :
    steinerUnaryThinPreparedLoadLoopMachine.step (preparedLoopCfg (some .feedDivider) words) =
      some (preparedLoopCfg (some (.move (.copy .outerTable))) {words with live := preparedLoopStepDivider::words.live}) := by
  change some (⟨some (.move (.copy .outerTable)),preparedLoopInitial,Function.update
    (preparedLoopTapes words) (preparedLoopSlot .live) (preparedLoopStepDivider::words.live)⟩ :
      steinerUnaryThinPreparedLoadLoopMachine.Cfg) = _
  rw [preparedLoopTapeWrite]
  rfl

private def preparedLoopFeed (fuel count : ℕ) (base before table suffix : List PreparedLoopSymbol) :
    PreparedLoopRun (preparedLoopReady (fuel+1) count base before table suffix)
      (preparedLoopCfg (some preparedLoopChildStart) {preparedLoopHeld fuel count base before table suffix with
        live := base++(table++preparedLoopStepDivider::(before++(table++suffix)))})
      (2*(base.length+before.length+suffix.length)+4*table.length+12) := by
  let held := preparedLoopHeld fuel count base before table suffix
  let inner := before++(table++suffix)
  let outer := table++preparedLoopStepDivider::inner
  have start := preparedLoopOne (preparedLoopCheckSome fuel count base before table suffix)
  have copySuffix := preparedLoopCopyFrame .suffix suffix held rfl
  have copyInner := preparedLoopCopyFrame .innerTable table {held with live := suffix} rfl
  have copyPrefix := preparedLoopCopyFrame .before before {held with live := table++suffix} rfl
  have divider := preparedLoopOne (preparedLoopDividerStep {held with live := inner})
  have copyOuter := preparedLoopCopyFrame .outerTable table {held with live := preparedLoopStepDivider::inner} rfl
  have copyBase := preparedLoopCopyFrame .base base {held with live := outer} rfl
  simp only [held,preparedLoopHeld,preparedLoopAfter,preparedLoopCopyPort,preparedLoopPut,List.append_nil]
    at copySuffix copyInner copyPrefix copyOuter copyBase
  have first := preparedLoopThen (preparedLoopThen start copySuffix) copyInner
  have second := preparedLoopThen (preparedLoopThen copyPrefix divider) copyOuter
  apply preparedLoopWithin (preparedLoopThen (preparedLoopThen first second) copyBase)
  omega

private noncomputable def preparedLoopMounted (held : PreparedLoopWords) (c : PreparedLoopChild.Cfg) :
    steinerUnaryThinPreparedLoadLoopMachine.Cfg :=
  StackIndexEmbedding.configuration preparedLoopChildSlots (preparedLoopTapes held)
    (preparedLoopChildTag.returningConfiguration .inspect c)

private theorem preparedLoopHeldBelow (fuel count : ℕ) (base before table suffix : List PreparedLoopSymbol)
    (i : Fin 60) (below : i.val < 53) :
    preparedLoopTapes (preparedLoopHeld fuel count base before table suffix) i = [] := by
  have apart (j : Fin 60) (above : 53 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [preparedLoopTapes,preparedLoopHeld,apart 53 (by decide),apart 54 (by decide),apart 55 (by decide),
    apart 56 (by decide),apart 57 (by decide),apart 59 (by decide)]

private theorem preparedLoopBoundary (fuel count : ℕ) (base before table suffix : List PreparedLoopSymbol)
    (port : Fin 53) (hostPort : PreparedLoopPort) (portEq : preparedLoopChildSlots port = preparedLoopSlot hostPort)
    (word : List PreparedLoopSymbol) (label : PreparedLoopLabel) (c : PreparedLoopChild.Cfg)
    (atLabel : (preparedLoopChildTag.returningConfiguration .inspect c).l = some label)
    (atRegister : c.var = PreparedLoopChild.initialState) (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    let held := preparedLoopHeld fuel count base before table suffix
    preparedLoopMounted held c = preparedLoopCfg (some label) (preparedLoopPut held hostPort word) := by
  intro held
  have tapes : StackIndexEmbedding.tapesAt preparedLoopChildSlots c.stk (preparedLoopTapes held) =
      Function.update (preparedLoopTapes held) (preparedLoopChildSlots port) word := by
    funext i
    by_cases used : ∃ j, preparedLoopChildSlots j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · have below : (preparedLoopChildSlots j).val < 53 := j.isLt
        rw [ite_eq_right same,Function.update_of_ne (preparedLoopChildSlots.injective.ne same),
          preparedLoopHeldBelow fuel count base before table suffix _ below]
    · have outside : ∀ j, preparedLoopChildSlots j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(preparedLoopChildTag.returningConfiguration .inspect c).l,(none,c.var),
    StackIndexEmbedding.tapesAt preparedLoopChildSlots (fun i => (c.stk i).map id) (preparedLoopTapes held)⟩ :
    steinerUnaryThinPreparedLoadLoopMachine.Cfg) = _
  simp only [List.map_id]
  rw [atLabel,atRegister,tapes,portEq,preparedLoopTapeWrite]
  rfl

private noncomputable def preparedLoopRunChild (fuel count : ℕ) (base before table suffix : List PreparedLoopSymbol)
    {input output : List PreparedLoopSymbol} {time : ℕ}
    (run : TM2OutputsInTime PreparedLoopChild input (some output) time) :
    let held := preparedLoopHeld fuel count base before table suffix
    PreparedLoopRun (preparedLoopCfg (some preparedLoopChildStart) {held with live := input})
      (preparedLoopCfg (some .inspect) {held with answer := output}) time := by
  intro held
  have move {a b : PreparedLoopChild.Cfg} (step : PreparedLoopChild.step a = some b) :
      steinerUnaryThinPreparedLoadLoopMachine.step (preparedLoopMounted held a) = some (preparedLoopMounted held b) := by
    have returned := preparedLoopChildTag.step_embedded_return .inspect (host := preparedLoopChildCode)
      (fun _ => rfl) step
    have lifted := StackIndexEmbedding.step_on preparedLoopChildSlots (base := preparedLoopChildCode) (preparedLoopTapes held)
      (preparedLoopChildTag.returningConfiguration .inspect a)
    rw [returned] at lifted
    rcases a with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some label => exact lifted
  have first := preparedLoopBoundary fuel count base before table suffix 0 .live rfl input preparedLoopChildStart
    (initList PreparedLoopChild input) rfl rfl (fun _ => rfl)
  have last := preparedLoopBoundary fuel count base before table suffix 3 .answer rfl output .inspect
    (haltList PreparedLoopChild output) rfl rfl (fun _ => rfl)
  have trace := iterate_map_some (preparedLoopMounted held) move run.steps run.evals_in_steps
  rw [first,last] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem preparedLoopInspectNone (fuel count : ℕ) (base before table suffix : List PreparedLoopSymbol) :
    let held := preparedLoopHeld fuel count base before table suffix
    steinerUnaryThinPreparedLoadLoopMachine.step (preparedLoopCfg (some .inspect) held) =
      some (preparedLoopCfg (some (.move .dropFuel)) held) := by
  intro held
  change some (⟨some (.move .dropFuel),preparedLoopInitial,Function.update
    (preparedLoopTapes held) (preparedLoopSlot .answer) []⟩ : steinerUnaryThinPreparedLoadLoopMachine.Cfg) = _
  rw [preparedLoopTapeWrite]
  rfl

private theorem preparedLoopInspectSome (fuel count : ℕ) (base before table suffix result : List PreparedLoopSymbol) :
    steinerUnaryThinPreparedLoadLoopMachine.step (preparedLoopCfg (some .inspect)
        {preparedLoopHeld fuel count base before table suffix with answer := preparedLoopMark::result}) =
      some (preparedLoopCfg (some (.move .dropTable))
        {preparedLoopHeld fuel (count+1) base before table suffix with answer := result}) := by
  let held := {preparedLoopHeld fuel count base before table suffix with answer := preparedLoopMark::result}
  change some (⟨some (.move .dropTable),preparedLoopInitial,
    Function.update (Function.update (preparedLoopTapes held) (preparedLoopSlot .answer) result) (preparedLoopSlot .count)
      (preparedLoopTally::(Function.update (preparedLoopTapes held) (preparedLoopSlot .answer) result) (preparedLoopSlot .count))⟩ :
    steinerUnaryThinPreparedLoadLoopMachine.Cfg) = _
  rw [preparedLoopTapeWrite,preparedLoopTapeRead,preparedLoopTapeWrite]
  rfl

private def preparedLoopNewTable (fuel count : ℕ) (base before table suffix result : List PreparedLoopSymbol) :
    PreparedLoopRun (preparedLoopCfg (some .inspect)
        {preparedLoopHeld fuel count base before table suffix with answer := preparedLoopMark::result})
      (preparedLoopReady fuel (count+1) base before result suffix) (table.length+result.length+3) := by
  let clean := preparedLoopHeld fuel (count+1) base before [] suffix
  have inspect := preparedLoopOne (preparedLoopInspectSome fuel count base before table suffix result)
  have drop := preparedLoopMove .dropTable table.reverse {clean with answer := result}
  have save := preparedLoopMove .saveUpdated result clean
  simp only [preparedLoopSource,preparedLoopDestination,preparedLoopAfter,preparedLoopGet,preparedLoopPut,
    clean,preparedLoopHeld,preparedLoopPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_nil,
    List.length_reverse] at drop save
  apply preparedLoopWithin (preparedLoopThen (preparedLoopThen inspect drop) save)
  omega

private theorem preparedLoopCountDividerStep (table : List PreparedLoopSymbol) (count : ℕ) :
    steinerUnaryThinPreparedLoadLoopMachine.step (preparedLoopCfg (some .countDivider)
        {answer := table,count := preparedLoopTallies count}) =
      some (preparedLoopCfg (some (.move .returnCount)) {answer := preparedLoopEnd::table,count := preparedLoopTallies count}) := by
  change some (⟨some (.move .returnCount),preparedLoopInitial,Function.update
    (preparedLoopTapes {answer := table,count := preparedLoopTallies count})
    (preparedLoopSlot .answer) (preparedLoopEnd::table)⟩ : steinerUnaryThinPreparedLoadLoopMachine.Cfg) = _
  rw [preparedLoopTapeWrite]
  rfl

private def preparedLoopFinish (fuel count : ℕ) (base before table suffix : List PreparedLoopSymbol) :
    PreparedLoopRun (preparedLoopCfg (some (.move .dropFuel)) (preparedLoopHeld fuel count base before table suffix))
      (haltList steinerUnaryThinPreparedLoadLoopMachine (preparedLoopKey count++table))
      (fuel+count+base.length+before.length+table.length+suffix.length+7) := by
  let c := preparedLoopTallies count
  let held : PreparedLoopWords := {count := c}
  let withTable := {held with table := table.reverse}
  have dropFuel := preparedLoopMove .dropFuel (preparedLoopTallies fuel)
    {withTable with base := base.reverse,before := before.reverse,suffix := suffix.reverse}
  have dropBase := preparedLoopMove .dropBase base.reverse {withTable with before := before.reverse,suffix := suffix.reverse}
  have dropBefore := preparedLoopMove .dropPrefix before.reverse {withTable with suffix := suffix.reverse}
  have dropSuffix := preparedLoopMove .dropSuffix suffix.reverse withTable
  have feedTable := preparedLoopMove .returnTable table.reverse held
  have delimiter := preparedLoopOne (preparedLoopCountDividerStep table count)
  have feedCount := preparedLoopMove .returnCount c {answer := preparedLoopEnd::table}
  simp only [preparedLoopSource,preparedLoopDestination,preparedLoopAfter,preparedLoopPut,preparedLoopGet,preparedLoopPrepend,
    held,withTable,List.foldl_cons,List.foldl_nil,List.reverse_reverse,List.length_reverse,List.append_nil]
    at dropFuel dropBase dropBefore dropSuffix feedTable feedCount
  rw [show c.reverse = c from preparedLoopTalliesReverse count] at feedCount
  have dropStatic := preparedLoopThen (preparedLoopThen (preparedLoopThen dropFuel dropBase) dropBefore) dropSuffix
  have print := preparedLoopThen (preparedLoopThen feedTable delimiter) feedCount
  rw [preparedLoopHalt]
  simp only [preparedLoopKey,List.append_assoc,List.singleton_append]
  apply preparedLoopWithin (preparedLoopThen dropStatic print)
  simp only [preparedLoopTallies,c,List.length_replicate]
  omega

private theorem preparedLoopEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private noncomputable def preparedLoopStepTime (size : ℕ) : ℕ :=
  steinerUnaryThinPreparedLoadStepMachine_polytime.time.eval (2*size)+6*size+15

private noncomputable def preparedLoopIterations {n : ℕ} (active keys : List (Fin n × Fin n))
    (cells : List (List Bool)) (ceiling : List Bool) (source target : Fin n) (supply fuel count size : ℕ)
    (countFits : fuel+count ≤ size)
    (frameFits : (preparedLoopFactor n).length+(preparedLoopPrefix active keys source target supply).length+
      (preparedLoopTable cells).length+(preparedLoopSuffix ceiling).length+1 ≤ size) :
    let B := preparedLoopFactor n
    let A := preparedLoopPrefix active keys source target supply
    let T := preparedLoopTable cells
    let C := preparedLoopSuffix ceiling
    let out := steinerThinPreparedLoadLoop active keys ceiling source target supply fuel cells
    PreparedLoopRun (preparedLoopReady fuel count B A T C)
      (haltList steinerUnaryThinPreparedLoadLoopMachine (encodeSteinerUnaryThinPreparedLoadLoopResult out.1 (count+out.2)))
      (fuel*preparedLoopStepTime size+2*size+8) := by
  intro B A T C out
  change B.length+A.length+T.length+C.length+1 ≤ size at frameFits
  induction fuel generalizing cells count with
  | zero =>
    have stop := preparedLoopOne (preparedLoopCheckNone count B A T C)
    have finish := preparedLoopFinish 0 count B A T C
    simp only [out,steinerThinPreparedLoadLoop,Nat.add_zero,Nat.zero_mul,Nat.zero_add,
      encodeSteinerUnaryThinPreparedLoadLoopResult]
    apply preparedLoopWithin (preparedLoopThen stop finish)
    omega
  | succ fuel ih =>
    let request := encodeSteinerUnaryThinPreparedLoadStep active keys cells ceiling source target supply
    let response := steinerUnaryThinPreparedLoadStepAnswer active keys cells ceiling source target supply
    let p := steinerUnaryThinPreparedLoadStepMachine_polytime.time
    let input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List (List Bool) × List Bool × Fin n × Fin n × ℕ :=
      ⟨n,active,keys,cells,ceiling,source,target,supply⟩
    have child : TM2OutputsInTime PreparedLoopChild request (some response) (p.eval request.length) := by
      simpa only [steinerUnaryThinPreparedLoadStepMachine_polytime,Equiv.refl,List.map_id_fun,id_eq,input,request,response,p]
        using steinerUnaryThinPreparedLoadStepMachine_polytime.outputsFun input
    have requestShape : request = B++(T++preparedLoopStepDivider::(A++(T++C))) :=
      preparedLoopStepFrame active keys cells ceiling source target supply
    have requestSize : request.length = B.length+A.length+2*T.length+C.length+1 := by
      rw [requestShape]
      simp only [List.length_append,List.length_cons]
      omega
    have requestFits : request.length ≤ 2*size := by omega
    have requestTime := preparedLoopEvalMono p requestFits
    change p.eval request.length ≤ p.eval (2*size) at requestTime
    have feed := preparedLoopFeed fuel count B A T C
    rw [← requestShape] at feed
    have call := preparedLoopThen feed (preparedLoopRunChild fuel count B A T C child)
    have nextCount : fuel+(count+1) ≤ size := by omega
    change PreparedLoopRun _ (haltList steinerUnaryThinPreparedLoadLoopMachine
      (encodeSteinerUnaryThinPreparedLoadLoopResult
        (steinerThinPreparedLoadLoop active keys ceiling source target supply (fuel+1) cells).1
        (count+(steinerThinPreparedLoadLoop active keys ceiling source target supply (fuel+1) cells).2))) _
    rw [steinerThinPreparedLoadLoop]
    cases reply : steinerThinPreparedLoadStep active keys cells ceiling source target supply with
    | none =>
      have emptyResponse : response = [] := by
        simp only [response,steinerUnaryThinPreparedLoadStepAnswer,reply,encodeSteinerUnaryThinPreparedLoadResult]
      rw [emptyResponse] at call
      have stop := preparedLoopOne (preparedLoopInspectNone fuel count B A T C)
      have finish := preparedLoopFinish fuel count B A T C
      simp only [Nat.add_zero,encodeSteinerUnaryThinPreparedLoadLoopResult]
      apply preparedLoopWithin (preparedLoopThen (preparedLoopThen call stop) finish)
      rw [Nat.succ_mul fuel (preparedLoopStepTime size)]
      change (2*(B.length+A.length+C.length)+4*T.length+12+p.eval request.length)+1+
        (fuel+count+B.length+A.length+T.length+C.length+7) ≤
          fuel*preparedLoopStepTime size+(p.eval (2*size)+6*size+15)+2*size+8
      omega
    | some next =>
      let T' := preparedLoopTable next
      have presentResponse : response = preparedLoopMark::T' := by
        simp only [response,steinerUnaryThinPreparedLoadStepAnswer,reply,encodeSteinerUnaryThinPreparedLoadResult,
          T',preparedLoopTable]
        rfl
      rw [presentResponse] at call
      have sameSize : T'.length = T.length := by
        simpa only [T',T,preparedLoopTable,List.length_map] using
          steinerThinPreparedLoadStep_length active keys cells next ceiling source target supply reply
      have nextFits : B.length+A.length+T'.length+C.length+1 ≤ size := by
        rw [sameSize]
        exact frameFits
      have load := preparedLoopNewTable fuel count B A T C T'
      let tail := steinerThinPreparedLoadLoop active keys ceiling source target supply fuel next
      have later := ih next (count+1) nextCount nextFits
      have countShape : count+(tail.2+1) = count+1+tail.2 := by omega
      change PreparedLoopRun _ (haltList steinerUnaryThinPreparedLoadLoopMachine
        (encodeSteinerUnaryThinPreparedLoadLoopResult tail.1 (count+(tail.2+1)))) _
      rw [countShape]
      apply preparedLoopWithin (preparedLoopThen (preparedLoopThen call load) later)
      rw [Nat.succ_mul fuel (preparedLoopStepTime size)]
      change (2*(B.length+A.length+C.length)+4*T.length+12+p.eval request.length)+(T.length+T'.length+3)+
        (fuel*preparedLoopStepTime size+2*size+8) ≤
          fuel*preparedLoopStepTime size+(p.eval (2*size)+6*size+15)+2*size+8
      omega

/-- The input bounds the number of iterations and the size of each fixed-width table. -/
noncomputable def steinerUnaryThinPreparedLoadLoopTime (size : ℕ) : ℕ :=
  size*preparedLoopStepTime size+3*size+9

/-- Run the whole prepared loop, preserving the exact final table and number of applied cuts. -/
noncomputable def steinerUnaryThinPreparedLoadLoopMachine_run {n : ℕ} (active keys : List (Fin n × Fin n))
    (cells : List (List Bool)) (ceiling : List Bool) (source target : Fin n) (supply fuel : ℕ) :
    let input := encodeSteinerUnaryThinPreparedLoadLoop active keys cells ceiling source target supply fuel
    TM2OutputsInTime steinerUnaryThinPreparedLoadLoopMachine input
      (some (steinerUnaryThinPreparedLoadLoopAnswer active keys cells ceiling source target supply fuel))
      (steinerUnaryThinPreparedLoadLoopTime input.length) := by
  let B := preparedLoopFactor n
  let A := preparedLoopPrefix active keys source target supply
  let T := preparedLoopTable cells
  let C := preparedLoopSuffix ceiling
  let I := encodeSteinerUnaryThinPreparedLoadLoop active keys cells ceiling source target supply fuel
  let X := I.length
  have frame : X = fuel+B.length+A.length+T.length+C.length+3 := by
    change ((preparedLoopTallies fuel++[preparedLoopEnd])++
      (B++(A++preparedLoopDivider::(T++preparedLoopDivider::C)))).length = _
    simp only [List.length_append,List.length_cons,List.length_nil,preparedLoopTallies,List.length_replicate]
    omega
  have fuelFits : fuel ≤ X := by omega
  have frameFits : B.length+A.length+T.length+C.length+1 ≤ X := by omega
  have prepare := preparedLoopPrepare fuel n A T C (preparedLoopPrefixSafe active keys source target supply)
    (preparedLoopTableSafe cells)
  have loop := preparedLoopIterations active keys cells ceiling source target supply fuel 0 X
    (Nat.add_zero fuel ▸ fuelFits) frameFits
  simp only [Nat.zero_add] at loop
  change TM2OutputsInTime steinerUnaryThinPreparedLoadLoopMachine I
    (some (steinerUnaryThinPreparedLoadLoopAnswer active keys cells ceiling source target supply fuel))
    (steinerUnaryThinPreparedLoadLoopTime X)
  apply preparedLoopWithin (preparedLoopThen prepare loop)
  have calls := Nat.mul_le_mul_right (preparedLoopStepTime X) fuelFits
  change X+1+(fuel*preparedLoopStepTime X+2*X+8) ≤ X*preparedLoopStepTime X+3*X+9
  omega

/-- One uniform polynomial accounts for all calls and clearing the shared archive. -/
noncomputable def steinerUnaryThinPreparedLoadLoopMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List (List Bool) × List Bool × Fin n × Fin n × ℕ × ℕ =>
        match input with
        | ⟨_,active,keys,cells,ceiling,source,target,supply,fuel⟩ =>
          encodeSteinerUnaryThinPreparedLoadLoop active keys cells ceiling source target supply fuel)
      id (fun input => match input with
        | ⟨_,active,keys,cells,ceiling,source,target,supply,fuel⟩ =>
          steinerUnaryThinPreparedLoadLoopAnswer active keys cells ceiling source target supply fuel) where
  tm := steinerUnaryThinPreparedLoadLoopMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*(steinerUnaryThinPreparedLoadStepMachine_polytime.time.comp (Polynomial.C 2*Polynomial.X)+
    Polynomial.C 6*Polynomial.X+Polynomial.C 15)+Polynomial.C 3*Polynomial.X+Polynomial.C 9
  outputsFun input := by
    rcases input with ⟨n,active,keys,cells,ceiling,source,target,supply,fuel⟩
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryThinPreparedLoadLoopTime,preparedLoopStepTime] using
      steinerUnaryThinPreparedLoadLoopMachine_run active keys cells ceiling source target supply fuel

end OnlineReachabilityPreservers
