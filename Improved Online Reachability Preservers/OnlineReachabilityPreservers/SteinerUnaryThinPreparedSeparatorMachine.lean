import OnlineReachabilityPreservers.SteinerBinaryThinCutWork
import OnlineReachabilityPreservers.SteinerBinaryFinInputWork
import OnlineReachabilityPreservers.SteinerUnaryThinCapacityTableMachine

/-! A prepared thin cut builds its signed table and runs the native bounded separator. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Use the supplied interval rows and the exact thin capacities of the current load table. -/
def steinerThinPreparedSeparatorRows {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply : ℕ) : Option (List (Fin n × Fin n)) :=
  steinerBoundedSeparatorRows active (steinerThinCapacitySignedRows active keys cells ceiling) source target supply

private theorem thinPreparedCodeInjective {n : ℕ} (code : Fin n → List Bool)
    (numeric : ∀ vertex, binaryWordValue (code vertex) = vertex.val) : Function.Injective code := by
  intro a b equal
  exact Fin.ext ((numeric a).symm.trans ((congrArg binaryWordValue equal).trans (numeric b)))

private theorem thinPreparedEmptyRoute {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    steinerSignedFlowTableOnRoute [] rows = rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change row::steinerSignedFlowTableOnRoute [] rows = row::rows
    rw [ih]

private theorem thinPreparedDiagonal {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (vertex : Fin n) (supply : ℕ) : steinerFlowAugmentations vertex vertex supply rows = (rows,supply) := by
  induction supply with
  | zero => rfl
  | succ supply ih =>
    rw [steinerFlowAugmentations,steinerFlowResidualPath_self]
    change let tail := steinerFlowAugmentations vertex vertex supply (steinerSignedFlowTableOnRoute [] rows)
      (tail.1,tail.2+1) = (rows,supply+1)
    rw [thinPreparedEmptyRoute,ih]

/-- The native source computation gives the same optional ordered cut as the bit-metered prepared separator. -/
theorem steinerThinPreparedSeparatorRows_binary {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (base ceiling : List Bool) (source target : Fin n) (supply : ℕ) (code : Fin n → List Bool) (width : ℕ)
    (size : binaryWordValue base = n) (numeric : ∀ vertex, binaryWordValue (code vertex) = vertex.val)
    (bounded : ∀ vertex, (code vertex).length ≤ width) :
    (binaryPreparedThinCutWithWork (binaryEncodeArcs code active) (binaryEncodeArcs code keys) base ceiling cells
      (code source) (code target) n supply).1 =
      (steinerThinPreparedSeparatorRows active keys cells ceiling source target supply).map (binaryEncodeArcs code) := by
  have injective := thinPreparedCodeInjective code numeric
  have diagonal := (binaryEqualWithWork_spec (code source) (code target)).1
  unfold binaryPreparedThinCutWithWork
  dsimp only
  rw [diagonal]
  by_cases equal : source = target
  · subst target
    simp only [decide_true,ite_true,steinerThinPreparedSeparatorRows,steinerBoundedSeparatorRows,thinPreparedDiagonal,Option.map_none]
  · have codeDiff : code source ≠ code target := fun same => equal (injective same)
    simp only [decide_eq_false codeDiff,Bool.false_eq_true,ite_false]
    rw [steinerThinCapacityWord_binary active cells base ceiling keys code width size numeric bounded]
    exact steinerBoundedSeparatorRows_binary_zero active _ source target supply code injective width bounded

/-- A correctly decoded complete table yields the same cut as the paper's prepared thin violation search. -/
theorem steinerThinPreparedSeparatorRows_refines {n width : ℕ} (G : Arcs (Fin n)) (demand : Fin n × Fin n)
    (table : FinThinLoadTable n) (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (interval : active.toFinset = intervalArcs G demand) (complete : ∀ e, e ∈ keys)
    (ceilingValue : binaryWordValue ceiling = G.card) (encoded : EncodesThinLoadTable table cells width) :
    let out := steinerThinPreparedSeparatorRows active keys cells ceiling demand.1 demand.2 G.card
    match fastThinViolation G demand table.read with
    | none => out = none
    | some side => ∃ cut : List (Fin n × Fin n), out = some cut ∧
        cut.toFinset = outgoingCut (intervalArcs G demand) side ∧ (active.Nodup → cut.Nodup) := by
  intro out
  let labels := n+1
  have enough : n+1 ≤ 2^labels := (show n+1 < 2^(n+1) from Nat.lt_two_pow_self).le
  let code : Fin n → List Bool := binaryFinLabel labels
  let base := binaryFinLabel labels (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1))
  have fits : n ≤ 2^labels := (Nat.le_succ n).trans enough
  have numeric (vertex : Fin n) : binaryWordValue (code vertex) = vertex.val := (binaryFinLabel_spec labels fits vertex).1
  have size : binaryWordValue base = n := (binaryFinLabel_spec labels enough _).1
  have bounded (vertex : Fin n) : (code vertex).length ≤ labels := (binaryFinLabel_spec labels fits vertex).2.le
  have agrees := (binaryPreparedThinCutWithWork_refines G demand table code numeric bounded active keys interval complete
    base ceiling size ceilingValue cells encoded).1
  have exactOutput := steinerThinPreparedSeparatorRows_binary active keys cells base ceiling demand.1 demand.2 G.card
    code labels size numeric bounded
  let word := binaryPreparedThinCutWithWork (binaryEncodeArcs code active) (binaryEncodeArcs code keys)
    base ceiling cells (code demand.1) (code demand.2) n G.card
  change word.1 = out.map (binaryEncodeArcs code) at exactOutput
  have injective := thinPreparedCodeInjective code numeric
  have lists : Function.Injective (binaryEncodeArcs code) := List.map_injective_iff.mpr (by
    intro a b same
    have first : code a.1 = code b.1 := congrArg (Prod.fst : List Bool × List Bool → List Bool) same
    have second : code a.2 = code b.2 := congrArg (Prod.snd : List Bool × List Bool → List Bool) same
    exact Prod.ext (injective first) (injective second))
  change (match fastThinViolation G demand table.read with
    | none => word.1 = none
    | some side => ∃ cut : List (Fin n × Fin n), word.1 = some (binaryEncodeArcs code cut) ∧
        cut.toFinset = outgoingCut (intervalArcs G demand) side ∧ (active.Nodup → cut.Nodup)) at agrees
  rw [exactOutput] at agrees
  cases expected : fastThinViolation G demand table.read with
  | none =>
    rw [expected] at agrees
    cases keep : out with
    | none => rfl
    | some cut =>
      rw [keep] at agrees
      contradiction
  | some side =>
    rw [expected] at agrees
    obtain ⟨cut,encodedCut,exactCut,nodup⟩ := agrees
    cases keep : out with
    | none => rw [keep] at encodedCut; contradiction
    | some actual =>
      have same : actual = cut := lists (Option.some.inj (by simpa only [keep,Option.map_some] using encodedCut))
      subst actual
      exact ⟨cut,rfl,exactCut,nodup⟩

private abbrev ThinPreparedSymbol := SteinerGraphSeedStartSymbol
private def thinPreparedTally : ThinPreparedSymbol := steinerGraphSeedWordSymbol (some true)
private def thinPreparedEnd : ThinPreparedSymbol := steinerGraphSeedWordSymbol none
private def thinPreparedMark : ThinPreparedSymbol := Sum.inl ()
private def thinPreparedDivider : ThinPreparedSymbol := steinerGraphSeedEarlyDivider
private def thinPreparedKey (n : ℕ) : List ThinPreparedSymbol := List.replicate n thinPreparedTally++[thinPreparedEnd]

private def thinPreparedPrefix {n : ℕ} (active : List (Fin n × Fin n)) (source target : Fin n) (supply : ℕ) : List ThinPreparedSymbol :=
  thinPreparedKey source.val++(encodeSteinerUnaryCutRowStream active++thinPreparedMark::
    (thinPreparedKey supply++thinPreparedKey target.val))

/-- The separator prefix and shared capacity input use one distinct outer delimiter. -/
def encodeSteinerUnaryThinPreparedSeparator {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply : ℕ) : List ThinPreparedSymbol :=
  thinPreparedPrefix active source target supply++thinPreparedDivider::encodeSteinerUnaryThinCapacityTable active keys cells ceiling

/-- The exact native cut frame, with a marker if and only if a cut was returned. -/
def steinerUnaryThinPreparedSeparatorAnswer {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply : ℕ) : List ThinPreparedSymbol :=
  steinerUnaryBoundedSeparatorAnswer active (steinerThinCapacitySignedRows active keys cells ceiling) source target supply

/-- The raw output encodes the optional ordered cut without ambiguity. -/
theorem steinerUnaryThinPreparedSeparatorAnswer_rows {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply : ℕ) :
    steinerUnaryThinPreparedSeparatorAnswer active keys cells ceiling source target supply =
      match steinerThinPreparedSeparatorRows active keys cells ceiling source target supply with
      | none => []
      | some cut => thinPreparedMark::encodeSteinerUnaryCutRowStream cut := rfl

private theorem thinPreparedInputShape {n : ℕ} (active keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (source target : Fin n) (supply : ℕ) :
    encodeSteinerUnaryBoundedSeparator active (steinerThinCapacitySignedRows active keys cells ceiling) source target supply =
      thinPreparedPrefix active source target supply++steinerUnaryThinCapacityTableAnswer active keys cells ceiling := by
  unfold thinPreparedPrefix steinerUnaryThinCapacityTableAnswer
  change thinPreparedKey source.val++(encodeSteinerUnaryCutRowStream active++thinPreparedMark::
    (thinPreparedKey supply++(thinPreparedKey target.val++_))) = _
  simp only [List.append_assoc,List.cons_append]

private theorem thinPreparedKeyNoDivider (value : ℕ) (symbol : ThinPreparedSymbol) (present : symbol ∈ thinPreparedKey value) :
    symbol ≠ thinPreparedDivider := by
  rcases List.mem_append.mp present with tally | delimiter
  · rw [List.eq_of_mem_replicate tally]
    decide
  · rw [List.mem_singleton.mp delimiter]
    decide

private theorem thinPreparedPrefixNoDivider {n : ℕ} (active : List (Fin n × Fin n)) (source target : Fin n) (supply : ℕ) :
    ∀ symbol ∈ thinPreparedPrefix active source target supply, symbol ≠ thinPreparedDivider := by
  intro symbol present
  rcases List.mem_append.mp present with sourceWord | rest
  · exact thinPreparedKeyNoDivider _ _ sourceWord
  · rcases List.mem_append.mp rest with arcWord | keys
    · obtain ⟨digit,_,rfl⟩ := List.mem_map.mp arcWord
      intro same
      cases same
    · rcases List.mem_cons.mp keys with delimiter | pair
      · subst symbol
        decide
      · rcases List.mem_append.mp pair with amount | targetWord
        · exact thinPreparedKeyNoDivider _ _ amount
        · exact thinPreparedKeyNoDivider _ _ targetWord

private abbrev ThinPreparedTable := steinerUnaryThinCapacityTableMachine
private abbrev ThinPreparedCut := steinerUnaryBoundedSeparatorMachine
private instance : Fintype ThinPreparedTable.Λ := ThinPreparedTable.ΛFin
private instance : Fintype ThinPreparedTable.σ := ThinPreparedTable.σFin
private instance : Fintype ThinPreparedCut.Λ := ThinPreparedCut.ΛFin
private instance : Fintype ThinPreparedCut.σ := ThinPreparedCut.σFin

private inductive ThinPreparedMove where
  | archiveTable | feedTable | feedPrefix
  deriving DecidableEq

private instance : Fintype ThinPreparedMove where
  elems := {.archiveTable,.feedTable,.feedPrefix}
  complete := by intro part; cases part <;> simp

private inductive ThinPreparedLabel where
  | prefix | move (part : ThinPreparedMove) | finish
  | table (label : ThinPreparedTable.Λ) | cut (label : ThinPreparedCut.Λ)
  deriving Fintype

private inductive ThinPreparedPort where
  | live | separator | table | archive | savedPrefix
  deriving DecidableEq

private def thinPreparedSlot : ThinPreparedPort → Fin 50
  | .live => 0
  | .separator => 3
  | .table => 22
  | .archive => 48
  | .savedPrefix => 49

private abbrev ThinPreparedRegister := Option ThinPreparedSymbol × ThinPreparedTable.σ × ThinPreparedCut.σ
private abbrev ThinPreparedCode := StackMachineTag.Program (Fin 50) ThinPreparedSymbol ThinPreparedLabel ThinPreparedRegister

private def thinPreparedInitial : ThinPreparedRegister := (none,ThinPreparedTable.initialState,ThinPreparedCut.initialState)
private def thinPreparedNext (label : ThinPreparedLabel) : ThinPreparedCode := load (fun _ => thinPreparedInitial) (goto fun _ => label)
private def thinPreparedStop : ThinPreparedCode := load (fun _ => thinPreparedInitial) halt
private def thinPreparedPop (port : ThinPreparedPort) (rest : ThinPreparedCode) : ThinPreparedCode :=
  pop (thinPreparedSlot port) (fun _ word => (word,ThinPreparedTable.initialState,ThinPreparedCut.initialState)) rest
private def thinPreparedKeep (ports : List ThinPreparedPort) (rest : ThinPreparedCode) : ThinPreparedCode :=
  ports.foldr (fun port code => push (thinPreparedSlot port) (fun r => r.1.getD thinPreparedDivider) code) rest

private def thinPreparedTableStart : ThinPreparedLabel := .table ThinPreparedTable.main
private def thinPreparedCutStart : ThinPreparedLabel := .cut ThinPreparedCut.main

private def thinPreparedSource : ThinPreparedMove → ThinPreparedPort
  | .archiveTable => .table
  | .feedTable => .archive
  | .feedPrefix => .savedPrefix

private def thinPreparedDestination : ThinPreparedMove → List ThinPreparedPort
  | .archiveTable => [.archive]
  | .feedTable | .feedPrefix => [.separator]

private def thinPreparedAfter : ThinPreparedMove → Option ThinPreparedLabel
  | .archiveTable => some (.move .feedTable)
  | .feedTable => some (.move .feedPrefix)
  | .feedPrefix => some thinPreparedCutStart

private def thinPreparedTableTag :
    StackMachineTag ThinPreparedSymbol ThinPreparedSymbol ThinPreparedTable.Λ ThinPreparedLabel
      ThinPreparedTable.σ ThinPreparedRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,ThinPreparedCut.initialState)
  readRegister r := r.2.1
  writeLabel := .table
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinPreparedCutTag :
    StackMachineTag ThinPreparedSymbol ThinPreparedSymbol ThinPreparedCut.Λ ThinPreparedLabel
      ThinPreparedCut.σ ThinPreparedRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,ThinPreparedTable.initialState,r)
  readRegister r := r.2.2
  writeLabel := .cut
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinPreparedSlots {k : ℕ} (upper : k ≤ 48) : Fin k ↪ Fin 50 where
  toFun i := ⟨i.val,(i.isLt.trans_le upper).trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 50 → ℕ) same)

private def thinPreparedTableSlots : Fin 23 ↪ Fin 50 := thinPreparedSlots (by decide)
private def thinPreparedCutSlots : Fin 48 ↪ Fin 50 := thinPreparedSlots (by decide)

private def thinPreparedTableCode : ThinPreparedLabel →
    StackMachineTag.Program (Fin 23) ThinPreparedSymbol ThinPreparedLabel ThinPreparedRegister
  | .table label => thinPreparedTableTag.returningStatement (.move .archiveTable) (ThinPreparedTable.m label)
  | _ => halt

private def thinPreparedCutCode : ThinPreparedLabel →
    StackMachineTag.Program (Fin 48) ThinPreparedSymbol ThinPreparedLabel ThinPreparedRegister
  | .cut label => thinPreparedCutTag.returningStatement .finish (ThinPreparedCut.m label)
  | _ => halt

private def thinPreparedProgram : ThinPreparedLabel → ThinPreparedCode
  | .prefix => thinPreparedPop .live <|
      branch (fun r => decide (r.1 = some thinPreparedDivider)) (thinPreparedNext thinPreparedTableStart)
        (thinPreparedKeep [.savedPrefix] (thinPreparedNext .prefix))
  | .move part => thinPreparedPop (thinPreparedSource part) <|
      branch (fun r => r.1.isSome)
        (thinPreparedKeep (thinPreparedDestination part) (thinPreparedNext (.move part)))
        ((thinPreparedAfter part).elim thinPreparedStop thinPreparedNext)
  | .table label => StackIndexEmbedding.statement thinPreparedTableSlots (thinPreparedTableCode (.table label))
  | .cut label => StackIndexEmbedding.statement thinPreparedCutSlots (thinPreparedCutCode (.cut label))
  | .finish => thinPreparedStop

/-- The native table builder feeds its exact output to the bounded separator. -/
abbrev steinerUnaryThinPreparedSeparatorMachine : FinTM2 where
  K := Fin 50
  k₀ := 0
  k₁ := 0
  Γ _ := ThinPreparedSymbol
  Λ := ThinPreparedLabel
  main := .prefix
  σ := ThinPreparedRegister
  initialState := thinPreparedInitial
  m := thinPreparedProgram

@[ext]
private structure ThinPreparedWords where
  live : List ThinPreparedSymbol := []
  separator : List ThinPreparedSymbol := []
  table : List ThinPreparedSymbol := []
  archive : List ThinPreparedSymbol := []
  savedPrefix : List ThinPreparedSymbol := []

private def thinPreparedGet (words : ThinPreparedWords) : ThinPreparedPort → List ThinPreparedSymbol
  | .live => words.live
  | .separator => words.separator
  | .table => words.table
  | .archive => words.archive
  | .savedPrefix => words.savedPrefix

private def thinPreparedPut (words : ThinPreparedWords) (port : ThinPreparedPort) (word : List ThinPreparedSymbol) : ThinPreparedWords :=
  match port with
  | .live => {words with live := word}
  | .separator => {words with separator := word}
  | .table => {words with table := word}
  | .archive => {words with archive := word}
  | .savedPrefix => {words with savedPrefix := word}

private def thinPreparedTapes (words : ThinPreparedWords) (i : Fin 50) : List ThinPreparedSymbol :=
  if i = 0 then words.live else if i = 3 then words.separator else if i = 22 then words.table
  else if i = 48 then words.archive else if i = 49 then words.savedPrefix else []

private def thinPreparedCfg (label : Option ThinPreparedLabel) (words : ThinPreparedWords) : steinerUnaryThinPreparedSeparatorMachine.Cfg :=
  ⟨label,thinPreparedInitial,thinPreparedTapes words⟩

private abbrev ThinPreparedRun (a b : steinerUnaryThinPreparedSeparatorMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinPreparedSeparatorMachine.step a (some b) time

private def thinPreparedOne {a b : steinerUnaryThinPreparedSeparatorMachine.Cfg}
    (step : steinerUnaryThinPreparedSeparatorMachine.step a = some b) : ThinPreparedRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def thinPreparedThen {a b c : steinerUnaryThinPreparedSeparatorMachine.Cfg} {x y : ℕ}
    (first : ThinPreparedRun a b x) (second : ThinPreparedRun b c y) : ThinPreparedRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def thinPreparedWithin {a b : steinerUnaryThinPreparedSeparatorMachine.Cfg} {x y : ℕ}
    (run : ThinPreparedRun a b x) (fits : x ≤ y) : ThinPreparedRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem thinPreparedTapeRead (words : ThinPreparedWords) (port : ThinPreparedPort) :
    thinPreparedTapes words (thinPreparedSlot port) = thinPreparedGet words port := by
  cases port <;> rfl

private theorem thinPreparedTapeWrite (words : ThinPreparedWords) (port : ThinPreparedPort) (data : List ThinPreparedSymbol) :
    Function.update (thinPreparedTapes words) (thinPreparedSlot port) data =
      thinPreparedTapes (thinPreparedPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem thinPreparedGetPut (words : ThinPreparedWords) (port read : ThinPreparedPort) (data : List ThinPreparedSymbol) :
    thinPreparedGet (thinPreparedPut words port data) read = if read = port then data else thinPreparedGet words read := by
  cases port <;> cases read <;> rfl

private theorem thinPreparedPutPut (words : ThinPreparedWords) (port : ThinPreparedPort)
    (first second : List ThinPreparedSymbol) :
    thinPreparedPut (thinPreparedPut words port first) port second = thinPreparedPut words port second := by
  cases port <;> rfl

private theorem thinPreparedWordsEq {a b : ThinPreparedWords} (equal : ∀ port, thinPreparedGet a port = thinPreparedGet b port) :
    a = b :=
  ThinPreparedWords.ext (equal .live) (equal .separator) (equal .table) (equal .archive) (equal .savedPrefix)

private def thinPreparedPrepend (ports : List ThinPreparedPort) (data : List ThinPreparedSymbol)
    (words : ThinPreparedWords) : ThinPreparedWords :=
  ports.foldl (fun ws port => thinPreparedPut ws port (data++thinPreparedGet ws port)) words

private theorem thinPreparedPrependRead (ports : List ThinPreparedPort) (unique : ports.Nodup)
    (data : List ThinPreparedSymbol) (words : ThinPreparedWords) (port : ThinPreparedPort) :
    thinPreparedGet (thinPreparedPrepend ports data words) port =
      if port ∈ ports then data++thinPreparedGet words port else thinPreparedGet words port := by
  induction ports generalizing words with
  | nil => simp [thinPreparedPrepend]
  | cons first rest ih =>
    let next := thinPreparedPut words first (data++thinPreparedGet words first)
    have separate := List.nodup_cons.mp unique
    change thinPreparedGet (thinPreparedPrepend rest data next) port =
      if port ∈ first::rest then data++thinPreparedGet words port else thinPreparedGet words port
    rw [ih separate.2,thinPreparedGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem thinPreparedPrependEmpty (ports : List ThinPreparedPort) (unique : ports.Nodup) (words : ThinPreparedWords) :
    thinPreparedPrepend ports [] words = words := by
  apply thinPreparedWordsEq
  intro port
  simp only [thinPreparedPrependRead ports unique,List.nil_append,ite_self]

private theorem thinPreparedPrependAppend (ports : List ThinPreparedPort) (unique : ports.Nodup)
    (first second : List ThinPreparedSymbol) (words : ThinPreparedWords) :
    thinPreparedPrepend ports first (thinPreparedPrepend ports second words) = thinPreparedPrepend ports (first++second) words := by
  apply thinPreparedWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [thinPreparedPrependRead ports unique,present,List.append_assoc]

private theorem thinPreparedPrependWrite (ports : List ThinPreparedPort) (unique : ports.Nodup)
    (part : ThinPreparedPort) (apart : part ∉ ports) (prefixWord data : List ThinPreparedSymbol) (words : ThinPreparedWords) :
    thinPreparedPrepend ports prefixWord (thinPreparedPut words part data) =
      thinPreparedPut (thinPreparedPrepend ports prefixWord words) part data := by
  apply thinPreparedWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [thinPreparedPrependRead ports unique,thinPreparedGetPut,apart]
  · simp [thinPreparedPrependRead ports unique,thinPreparedGetPut,same]

private theorem thinPreparedKeepStepAux (ports : List ThinPreparedPort) (symbol : ThinPreparedSymbol)
    (rest : ThinPreparedCode) (words : ThinPreparedWords) :
    TM2.stepAux (thinPreparedKeep ports rest)
        (some symbol,ThinPreparedTable.initialState,ThinPreparedCut.initialState)
        (thinPreparedTapes words) =
      TM2.stepAux rest
        (some symbol,ThinPreparedTable.initialState,ThinPreparedCut.initialState)
        (thinPreparedTapes (thinPreparedPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (thinPreparedKeep ports rest) _ (Function.update (thinPreparedTapes words) (thinPreparedSlot port)
        (symbol::thinPreparedTapes words (thinPreparedSlot port))) = _
    rw [thinPreparedTapeRead,thinPreparedTapeWrite]
    exact ih _

private theorem thinPreparedMoveUnique (part : ThinPreparedMove) : (thinPreparedDestination part).Nodup := by
  cases part <;> decide +revert

private theorem thinPreparedMoveApart (part : ThinPreparedMove) : thinPreparedSource part ∉ thinPreparedDestination part := by
  cases part <;> decide +revert

private theorem thinPreparedMoveOne (part : ThinPreparedMove) (symbol : ThinPreparedSymbol) (tail : List ThinPreparedSymbol)
    (words : ThinPreparedWords) :
    steinerUnaryThinPreparedSeparatorMachine.step
      (thinPreparedCfg (some (.move part)) (thinPreparedPut words (thinPreparedSource part) (symbol::tail))) =
      some (thinPreparedCfg (some (.move part))
        (thinPreparedPut (thinPreparedPrepend (thinPreparedDestination part) [symbol] words) (thinPreparedSource part) tail)) := by
  change some (TM2.stepAux (thinPreparedProgram (.move part)) thinPreparedInitial
    (thinPreparedTapes (thinPreparedPut words (thinPreparedSource part) (symbol::tail)))) = _
  simp only [thinPreparedProgram,thinPreparedPop,TM2.stepAux,thinPreparedTapeRead,thinPreparedGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,thinPreparedTapeWrite,thinPreparedPutPut]
  rw [thinPreparedKeepStepAux,thinPreparedPrependWrite _ (thinPreparedMoveUnique part) _ (thinPreparedMoveApart part)]
  rfl

private theorem thinPreparedMoveLast (part : ThinPreparedMove) (words : ThinPreparedWords) :
    steinerUnaryThinPreparedSeparatorMachine.step
      (thinPreparedCfg (some (.move part)) (thinPreparedPut words (thinPreparedSource part) [])) =
      some (thinPreparedCfg (thinPreparedAfter part) (thinPreparedPut words (thinPreparedSource part) [])) := by
  change some (TM2.stepAux (thinPreparedProgram (.move part)) thinPreparedInitial
    (thinPreparedTapes (thinPreparedPut words (thinPreparedSource part) []))) = _
  simp only [thinPreparedProgram,thinPreparedPop,TM2.stepAux,thinPreparedTapeRead,thinPreparedGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,thinPreparedTapeWrite,thinPreparedPutPut]
  cases thinPreparedAfter part <;> rfl

private def thinPreparedMove (part : ThinPreparedMove) (word : List ThinPreparedSymbol) (words : ThinPreparedWords) :
    ThinPreparedRun (thinPreparedCfg (some (.move part)) (thinPreparedPut words (thinPreparedSource part) word))
      (thinPreparedCfg (thinPreparedAfter part) (thinPreparedPut
        (thinPreparedPrepend (thinPreparedDestination part) word.reverse words) (thinPreparedSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,thinPreparedPrependEmpty _ (thinPreparedMoveUnique part)]
    exact thinPreparedOne (thinPreparedMoveLast part words)
  | cons symbol word ih =>
    have first := thinPreparedOne (thinPreparedMoveOne part symbol word words)
    have all := thinPreparedThen first (ih (thinPreparedPrepend (thinPreparedDestination part) [symbol] words))
    rw [thinPreparedPrependAppend _ (thinPreparedMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem thinPreparedInit (word : List ThinPreparedSymbol) :
    initList steinerUnaryThinPreparedSeparatorMachine word = thinPreparedCfg (some .prefix) {live := word} := by
  apply congrArg (fun stk : Fin 50 → List ThinPreparedSymbol =>
    (⟨some .prefix,thinPreparedInitial,stk⟩ : steinerUnaryThinPreparedSeparatorMachine.Cfg))
  funext i
  simp [steinerUnaryThinPreparedSeparatorMachine,thinPreparedTapes]

private theorem thinPreparedHalt (word : List ThinPreparedSymbol) :
    haltList steinerUnaryThinPreparedSeparatorMachine word = thinPreparedCfg none {live := word} := by
  apply congrArg (fun stk : Fin 50 → List ThinPreparedSymbol =>
    (⟨none,thinPreparedInitial,stk⟩ : steinerUnaryThinPreparedSeparatorMachine.Cfg))
  funext i
  simp [steinerUnaryThinPreparedSeparatorMachine,thinPreparedTapes]

private theorem thinPreparedReadSymbol (symbol : ThinPreparedSymbol) (remaining saved : List ThinPreparedSymbol)
    (notDivider : symbol ≠ thinPreparedDivider) :
    steinerUnaryThinPreparedSeparatorMachine.step
      (thinPreparedCfg (some .prefix) {live := symbol::remaining,savedPrefix := saved}) =
      some (thinPreparedCfg (some .prefix) {live := remaining,savedPrefix := symbol::saved}) := by
  change some (TM2.stepAux (thinPreparedProgram .prefix) thinPreparedInitial
    (thinPreparedTapes {live := symbol::remaining,savedPrefix := saved})) = _
  simp only [thinPreparedProgram,thinPreparedPop,TM2.stepAux,thinPreparedTapeRead,thinPreparedGet,thinPreparedTapeWrite,
    List.head?_cons,List.tail_cons,Option.some.injEq,notDivider,decide_false,Bool.cond_false,
    thinPreparedKeep,List.foldr_cons,List.foldr_nil,Option.getD_some,thinPreparedPut,thinPreparedNext]
  rfl

private theorem thinPreparedReadDivider (remaining saved : List ThinPreparedSymbol) :
    steinerUnaryThinPreparedSeparatorMachine.step
      (thinPreparedCfg (some .prefix) {live := thinPreparedDivider::remaining,savedPrefix := saved}) =
      some (thinPreparedCfg (some thinPreparedTableStart) {live := remaining,savedPrefix := saved}) := by
  change some (⟨some thinPreparedTableStart,thinPreparedInitial,
    Function.update (thinPreparedTapes {live := thinPreparedDivider::remaining,savedPrefix := saved})
      (thinPreparedSlot .live) remaining⟩ : steinerUnaryThinPreparedSeparatorMachine.Cfg) = _
  rw [thinPreparedTapeWrite]
  rfl

private def thinPreparedReadPrefix (word remaining saved : List ThinPreparedSymbol)
    (noDivider : ∀ symbol ∈ word, symbol ≠ thinPreparedDivider) :
    ThinPreparedRun (thinPreparedCfg (some .prefix) {live := word++thinPreparedDivider::remaining,savedPrefix := saved})
      (thinPreparedCfg (some thinPreparedTableStart) {live := remaining,savedPrefix := word.reverse++saved})
      (word.length+1) := by
  induction word generalizing saved with
  | nil => exact thinPreparedOne (thinPreparedReadDivider remaining saved)
  | cons symbol word ih =>
    have first := thinPreparedOne (thinPreparedReadSymbol symbol (word++thinPreparedDivider::remaining) saved
      (noDivider symbol List.mem_cons_self))
    have tail := ih (symbol::saved) (fun other present => noDivider other (List.mem_cons_of_mem _ present))
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_comm] using thinPreparedThen first tail

private def thinPreparedStart (word remaining : List ThinPreparedSymbol)
    (noDivider : ∀ symbol ∈ word, symbol ≠ thinPreparedDivider) :
    ThinPreparedRun (initList steinerUnaryThinPreparedSeparatorMachine (word++thinPreparedDivider::remaining))
      (thinPreparedCfg (some thinPreparedTableStart) {live := remaining,savedPrefix := word.reverse}) (word.length+1) := by
  rw [thinPreparedInit]
  simpa only [List.append_nil] using thinPreparedReadPrefix word remaining [] noDivider

private def thinPreparedFeed (table prefixWord : List ThinPreparedSymbol) :
    ThinPreparedRun (thinPreparedCfg (some (.move .archiveTable)) {table := table,savedPrefix := prefixWord.reverse})
      (thinPreparedCfg (some thinPreparedCutStart) {separator := prefixWord++table}) (2*table.length+prefixWord.length+3) := by
  have archive := thinPreparedMove .archiveTable table {savedPrefix := prefixWord.reverse}
  have feedTable := thinPreparedMove .feedTable table.reverse {savedPrefix := prefixWord.reverse}
  have feedPrefix := thinPreparedMove .feedPrefix prefixWord.reverse {separator := table}
  simp only [thinPreparedSource,thinPreparedDestination,thinPreparedAfter,thinPreparedPut,thinPreparedGet,thinPreparedPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at archive feedTable feedPrefix
  apply thinPreparedWithin (thinPreparedThen (thinPreparedThen archive feedTable) feedPrefix)
  omega

private noncomputable def thinPreparedMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 50)
    (tag : StackMachineTag ThinPreparedSymbol ThinPreparedSymbol L ThinPreparedLabel R ThinPreparedRegister)
    (returnTo : ThinPreparedLabel) (prefixWord : List ThinPreparedSymbol)
    (c : Turing.TM2.Cfg (fun _ : Fin k => ThinPreparedSymbol) L R) : steinerUnaryThinPreparedSeparatorMachine.Cfg :=
  StackIndexEmbedding.configuration slot (thinPreparedTapes {savedPrefix := prefixWord}) (tag.returningConfiguration returnTo c)

private noncomputable def thinPreparedMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 50)
    (tag : StackMachineTag ThinPreparedSymbol ThinPreparedSymbol L ThinPreparedLabel R ThinPreparedRegister)
    (returnTo : ThinPreparedLabel) (prefixWord : List ThinPreparedSymbol)
    (base : L → StackMachineTag.Program (Fin k) ThinPreparedSymbol L R)
    (code : ThinPreparedLabel → StackMachineTag.Program (Fin k) ThinPreparedSymbol ThinPreparedLabel ThinPreparedRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, thinPreparedProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => ThinPreparedSymbol) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    ThinPreparedRun (thinPreparedMounted slot tag returnTo prefixWord a) (thinPreparedMounted slot tag returnTo prefixWord b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => ThinPreparedSymbol) L R} (step : TM2.step base c = some d) :
      steinerUnaryThinPreparedSeparatorMachine.step (thinPreparedMounted slot tag returnTo prefixWord c) =
        some (thinPreparedMounted slot tag returnTo prefixWord d) := by
    have returned := tag.step_embedded_return returnTo tagged step
    have lifted := StackIndexEmbedding.step_on slot (base := code) (thinPreparedTapes {savedPrefix := prefixWord})
      (tag.returningConfiguration returnTo c)
    rw [returned] at lifted
    rcases c with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lifted
      rw [← mounted l] at lifted
      exact lifted
  have trace := iterate_map_some (thinPreparedMounted slot tag returnTo prefixWord) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem thinPreparedHeldBelow (prefixWord : List ThinPreparedSymbol) (i : Fin 50) (below : i.val < 48) :
    thinPreparedTapes {savedPrefix := prefixWord} i = [] := by
  have apart (j : Fin 50) (above : 48 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [thinPreparedTapes,apart 48 (by decide),apart 49 (by decide)]

private theorem thinPreparedBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 50) (below : ∀ i, (slot i).val < 48)
    (tag : StackMachineTag ThinPreparedSymbol ThinPreparedSymbol L ThinPreparedLabel R ThinPreparedRegister)
    (write : tag.writeSymbol = id) (returnTo label : ThinPreparedLabel) (prefixWord : List ThinPreparedSymbol)
    (port : Fin k) (hostPort : ThinPreparedPort) (portEq : slot port = thinPreparedSlot hostPort)
    (word : List ThinPreparedSymbol) (c : Turing.TM2.Cfg (fun _ : Fin k => ThinPreparedSymbol) L R)
    (atLabel : (tag.returningConfiguration returnTo c).l = some label) (atRegister : tag.writeRegister c.var = thinPreparedInitial)
    (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    thinPreparedMounted slot tag returnTo prefixWord c =
      thinPreparedCfg (some label) (thinPreparedPut {savedPrefix := prefixWord} hostPort word) := by
  let saved : ThinPreparedWords := {savedPrefix := prefixWord}
  have tapes : StackIndexEmbedding.tapesAt slot c.stk (thinPreparedTapes saved) =
      Function.update (thinPreparedTapes saved) (slot port) word := by
    funext i
    by_cases used : ∃ j, slot j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · rw [ite_eq_right same,Function.update_of_ne (slot.injective.ne same),thinPreparedHeldBelow prefixWord _ (below j)]
    · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (thinPreparedTapes saved)⟩ :
    steinerUnaryThinPreparedSeparatorMachine.Cfg) = _
  simp only [write,List.map_id]
  rw [atLabel,atRegister,tapes,portEq,thinPreparedTapeWrite]
  rfl

private noncomputable def thinPreparedRunTable (prefixWord : List ThinPreparedSymbol)
    {input output : List ThinPreparedSymbol} {time : ℕ} (run : TM2OutputsInTime ThinPreparedTable input (some output) time) :
    ThinPreparedRun (thinPreparedCfg (some thinPreparedTableStart) {live := input,savedPrefix := prefixWord})
      (thinPreparedCfg (some (.move .archiveTable)) {table := output,savedPrefix := prefixWord}) time := by
  let returnTo : ThinPreparedLabel := .move .archiveTable
  have below (i : Fin 23) : (thinPreparedTableSlots i).val < 48 := i.isLt.trans_le (by decide)
  have first := thinPreparedBoundary thinPreparedTableSlots below thinPreparedTableTag rfl returnTo thinPreparedTableStart
    prefixWord 0 .live rfl input (initList ThinPreparedTable input) rfl rfl (fun _ => rfl)
  have last := thinPreparedBoundary thinPreparedTableSlots below thinPreparedTableTag rfl returnTo returnTo
    prefixWord 22 .table rfl output (haltList ThinPreparedTable output) rfl rfl (fun _ => rfl)
  have lifted := thinPreparedMountRun thinPreparedTableSlots thinPreparedTableTag returnTo prefixWord ThinPreparedTable.m
    thinPreparedTableCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def thinPreparedRunCut {input output : List ThinPreparedSymbol} {time : ℕ}
    (run : TM2OutputsInTime ThinPreparedCut input (some output) time) :
    ThinPreparedRun (thinPreparedCfg (some thinPreparedCutStart) {separator := input})
      (haltList steinerUnaryThinPreparedSeparatorMachine output) (time+1) := by
  have below (i : Fin 48) : (thinPreparedCutSlots i).val < 48 := i.isLt
  have first := thinPreparedBoundary thinPreparedCutSlots below thinPreparedCutTag rfl .finish thinPreparedCutStart
    [] 3 .separator rfl input (initList ThinPreparedCut input) rfl rfl (fun _ => rfl)
  have last := thinPreparedBoundary thinPreparedCutSlots below thinPreparedCutTag rfl .finish .finish
    [] 0 .live rfl output (haltList ThinPreparedCut output) rfl rfl (fun _ => rfl)
  have lifted := thinPreparedMountRun thinPreparedCutSlots thinPreparedCutTag .finish [] ThinPreparedCut.m
    thinPreparedCutCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  rw [thinPreparedHalt]
  exact thinPreparedThen lifted (thinPreparedOne rfl)

private theorem thinPreparedEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- The quadratic bound on the signed frame also bounds the separator input. -/
noncomputable def steinerUnaryThinPreparedSeparatorTime (size : ℕ) : ℕ :=
  let maximum := size+size*size
  steinerUnaryThinCapacityTableMachine_polytime.time.eval size+
    steinerUnaryBoundedSeparatorMachine_polytime.time.eval maximum+2*maximum+5

/-- Construct the signed table and return exactly the separator's optional ordered cut. -/
noncomputable def steinerUnaryThinPreparedSeparatorMachine_run {n : ℕ} (active keys : List (Fin n × Fin n))
    (cells : List (List Bool)) (ceiling : List Bool) (source target : Fin n) (supply : ℕ) :
    let input := encodeSteinerUnaryThinPreparedSeparator active keys cells ceiling source target supply
    TM2OutputsInTime steinerUnaryThinPreparedSeparatorMachine input
      (some (steinerUnaryThinPreparedSeparatorAnswer active keys cells ceiling source target supply))
      (steinerUnaryThinPreparedSeparatorTime input.length) := by
  let I := encodeSteinerUnaryThinPreparedSeparator active keys cells ceiling source target supply
  let X := I.length
  let P := thinPreparedPrefix active source target supply
  let T := encodeSteinerUnaryThinCapacityTable active keys cells ceiling
  let F := steinerUnaryThinCapacityTableAnswer active keys cells ceiling
  let rows := steinerThinCapacitySignedRows active keys cells ceiling
  let Q := encodeSteinerUnaryBoundedSeparator active rows source target supply
  let O := steinerUnaryThinPreparedSeparatorAnswer active keys cells ceiling source target supply
  let p := steinerUnaryThinCapacityTableMachine_polytime.time
  let q := steinerUnaryBoundedSeparatorMachine_polytime.time
  have size : X = P.length+T.length+1 := by
    change (P++thinPreparedDivider::T).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have tableFits : T.length ≤ X := by omega
  have outputFits : F.length ≤ T.length+T.length*T.length := steinerUnaryThinCapacityTableAnswer_length_le active keys cells ceiling
  have frame : Q = P++F := thinPreparedInputShape active keys cells ceiling source target supply
  have length : Q.length = P.length+F.length := by rw [frame,List.length_append]
  have square := Nat.mul_le_mul tableFits tableFits
  have fullFrameFits : Q.length ≤ X+X*X := by omega
  have tableTime := thinPreparedEvalMono p tableFits
  have separatorTime := thinPreparedEvalMono q fullFrameFits
  change p.eval T.length ≤ p.eval X at tableTime
  change q.eval Q.length ≤ q.eval (X+X*X) at separatorTime
  let tableRequest : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List (List Bool) × List Bool :=
    ⟨n,active,keys,cells,ceiling⟩
  have tableRun : TM2OutputsInTime ThinPreparedTable T (some F) (p.eval T.length) := by
    simpa only [steinerUnaryThinCapacityTableMachine_polytime,Equiv.refl,List.map_id_fun,id_eq,tableRequest,p,T,F] using
      steinerUnaryThinCapacityTableMachine_polytime.outputsFun tableRequest
  let cutRequest : Σ n : ℕ, List (Fin n × Fin n) × List (BinaryCapacityFlowRow (Fin n × Fin n)) × Fin n × Fin n × ℕ :=
    ⟨n,active,rows,source,target,supply⟩
  have separatorRun : TM2OutputsInTime ThinPreparedCut Q (some O) (q.eval Q.length) := by
    simpa only [steinerUnaryBoundedSeparatorMachine_polytime,Equiv.refl,List.map_id_fun,id_eq,cutRequest,q,Q,O,
      steinerUnaryThinPreparedSeparatorAnswer,rows] using steinerUnaryBoundedSeparatorMachine_polytime.outputsFun cutRequest
  have start := thinPreparedStart P T (thinPreparedPrefixNoDivider active source target supply)
  have build := thinPreparedRunTable P.reverse tableRun
  have feed := thinPreparedFeed F P
  rw [← frame] at feed
  have cut := thinPreparedRunCut separatorRun
  change TM2OutputsInTime steinerUnaryThinPreparedSeparatorMachine I (some O) (steinerUnaryThinPreparedSeparatorTime X)
  apply thinPreparedWithin (thinPreparedThen (thinPreparedThen (thinPreparedThen start build) feed) cut)
  change P.length+1+p.eval T.length+(2*F.length+P.length+3)+(q.eval Q.length+1) ≤
    p.eval X+q.eval (X+X*X)+2*(X+X*X)+5
  omega

/-- One uniform transition polynomial for the complete supplied-interval cut computation. -/
noncomputable def steinerUnaryThinPreparedSeparatorMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List (List Bool) × List Bool × Fin n × Fin n × ℕ =>
        match input with
        | ⟨_,active,keys,cells,ceiling,source,target,supply⟩ =>
          encodeSteinerUnaryThinPreparedSeparator active keys cells ceiling source target supply)
      id (fun input => match input with
        | ⟨_,active,keys,cells,ceiling,source,target,supply⟩ =>
          steinerUnaryThinPreparedSeparatorAnswer active keys cells ceiling source target supply) where
  tm := steinerUnaryThinPreparedSeparatorMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let maximum := (Polynomial.X : Polynomial ℕ)+Polynomial.X*Polynomial.X
    steinerUnaryThinCapacityTableMachine_polytime.time+steinerUnaryBoundedSeparatorMachine_polytime.time.comp maximum+
      Polynomial.C 2*maximum+Polynomial.C 5
  outputsFun input := by
    rcases input with ⟨n,active,keys,cells,ceiling,source,target,supply⟩
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryThinPreparedSeparatorTime] using
      steinerUnaryThinPreparedSeparatorMachine_run active keys cells ceiling source target supply

end OnlineReachabilityPreservers
