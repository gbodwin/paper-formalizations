import OnlineReachabilityPreservers.SteinerUnaryWeightedCapacityTableMachine

/-! Feed the signed weighted capacities into the verified bounded separator. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The weighted separator starts the exact native residual search with zero flow. -/
def steinerWeightedSeparatorRows {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) : Option (List (Fin n × Fin n)) :=
  steinerBoundedSeparatorRows arcs (steinerWeightedCapacitySignedRows free ceiling supply rows) source target supply

/-- The marked optional cut agrees with the metered weighted violation. -/
theorem steinerWeightedSeparatorRows_binary {n labels : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) (code : Fin n → List Bool)
    (injective : Function.Injective code) (bounded : ∀ v, (code v).length ≤ labels)
    (matching : ∀ row ∈ rows, row.labels = (code row.arc.1,code row.arc.2)) :
    (binaryWeightedViolationWithWork (binaryEncodeArcs code arcs) (binaryEncodeArcs code free) ceiling rows
      (code source) (code target) n supply).1 =
      (steinerWeightedSeparatorRows arcs free ceiling rows source target supply).map (binaryEncodeArcs code) := by
  let table := steinerWeightedCapacitySignedRows free ceiling supply rows
  have zero := steinerWeightedCapacitySignedRows_binary free ceiling supply rows code injective bounded matching
  unfold binaryWeightedViolationWithWork binaryFindLowCapacityOutgoingCutWithWork
  dsimp only
  rw [zero]
  have same := steinerBoundedSeparatorRows_binary arcs table source target supply code injective labels bounded
  let out := (binaryUnitAugmentationsWithWork (code source) (code target) n supply
    (binaryEncodeCapacityFlowRows code table)).1
  by_cases sent : out.2 = supply
  · simpa only [out,table,sent,ite_true,steinerWeightedSeparatorRows] using same
  · simpa only [out,table,sent,ite_false,steinerWeightedSeparatorRows] using same

private theorem weightedSeparatorCodeList {n : ℕ} (code : Fin n → List Bool) (injective : Function.Injective code) :
    Function.Injective (binaryEncodeArcs code) := by
  unfold binaryEncodeArcs
  apply List.map_injective_iff.mpr
  intro x y same
  exact Prod.ext (injective (congrArg Prod.fst same)) (injective (congrArg Prod.snd same))

/-- Complete represented keys yield exactly the weighted network's violated outgoing cut. -/
theorem steinerWeightedSeparatorRows_refines {n labels costWidth amountWidth : ℕ} (arcs free : List (Fin n × Fin n))
    (source target : Fin n) (supply : ℕ) (weight charges : (Fin n × Fin n) → ℕ)
    (positive : ∀ e ∈ arcs.toFinset, 0 < weight e) (ceiling : List Bool) (supplyWord : binaryWordValue ceiling = supply)
    (code : Fin n → List Bool) (injective : Function.Injective code) (bounded : ∀ v, (code v).length ≤ labels)
    (rows : List (BinaryWeightedPairRow (Fin n))) (complete : ∀ e, e ∈ rows.map BinaryWeightedPairRow.arc)
    (represented : ∀ row ∈ rows, row.Encodes arcs.toFinset weight charges code costWidth amountWidth) :
    let native := steinerWeightedSeparatorRows arcs free ceiling rows source target supply
    match weightedNetworkViolation arcs.toFinset ⟨free.toFinset,source,target⟩ weight supply charges with
    | none => native = none
    | some C => ∃ cut : List (Fin n × Fin n), native = some cut ∧ cut.toFinset = C ∧ (arcs.Nodup → cut.Nodup) := by
  dsimp only
  let native := steinerWeightedSeparatorRows arcs free ceiling rows source target supply
  have exact := (binaryWeightedViolationWithWork_refines arcs free source target supply weight charges
    positive ceiling supplyWord code injective labels costWidth amountWidth bounded rows complete represented).1
  have matching (row : BinaryWeightedPairRow (Fin n)) (present : row ∈ rows) := (represented row present).1
  simp only [Fintype.card_fin] at exact
  rw [steinerWeightedSeparatorRows_binary arcs free ceiling rows source target supply code injective bounded matching] at exact
  generalize weightedNetworkViolation arcs.toFinset ⟨free.toFinset,source,target⟩ weight supply charges = violation at exact ⊢
  cases violation with
  | none =>
    change native.map (binaryEncodeArcs code) = none at exact
    change native = none
    cases reply : native with
    | none => rfl
    | some cut => simp [reply] at exact
  | some C =>
    change ∃ cut : List (Fin n × Fin n), native.map (binaryEncodeArcs code) = some (binaryEncodeArcs code cut) ∧
      cut.toFinset = C ∧ (arcs.Nodup → cut.Nodup) at exact
    change ∃ cut : List (Fin n × Fin n), native = some cut ∧ cut.toFinset = C ∧ (arcs.Nodup → cut.Nodup)
    obtain ⟨cut,reply,cutset,unique⟩ := exact
    cases found : native with
    | none => simp [found] at reply
    | some selected =>
      rw [found,Option.map_some] at reply
      have same := weightedSeparatorCodeList code injective (Option.some.inj reply)
      subst selected
      exact ⟨cut,rfl,cutset,unique⟩

private abbrev WeightedSepSymbol := SteinerWeightedCapacityTableSymbol
private def weightedSepMark : WeightedSepSymbol := Sum.inl ()
private def weightedSepWrap (raw : List SteinerGraphSeedStartSymbol) : List WeightedSepSymbol := raw.map Sum.inr
private def weightedSepKey (value : ℕ) : List SteinerGraphSeedStartSymbol :=
  List.replicate value (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none]
private def weightedSepHeader {n : ℕ} (arcs : List (Fin n × Fin n)) (source target : Fin n) (supply : ℕ) :
    List SteinerGraphSeedStartSymbol :=
  weightedSepKey source.val++(encodeSteinerUnaryCutRowStream arcs++Sum.inl ()::(weightedSepKey supply++weightedSepKey target.val))

private theorem weightedSepHeaderShape {n : ℕ} (arcs : List (Fin n × Fin n)) (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) (supply : ℕ) :
    encodeSteinerUnaryBoundedSeparator arcs rows source target supply =
      weightedSepHeader arcs source target supply++encodeSteinerUnaryResidualGraph rows := by
  let G := encodeSteinerUnaryResidualGraph rows
  let K := encodeSteinerUnaryCutRowStream arcs
  let S := weightedSepKey source.val
  let U := weightedSepKey supply
  let T := weightedSepKey target.val
  change S++(K++Sum.inl ()::(U++(T++G))) = (S++(K++Sum.inl ()::(U++T)))++G
  simp only [List.append_assoc,List.cons_append]

/-- Supply the raw separation header before the signed-capacity construction frame. -/
def encodeSteinerUnaryWeightedSeparator {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) : List WeightedSepSymbol :=
  weightedSepWrap (weightedSepHeader arcs source target supply)++weightedSepMark::
    encodeSteinerUnaryWeightedCapacityTable free ceiling supply rows

/-- Exhausting the supply gives no cut. A reported cut has the existing separator's marker. -/
def steinerUnaryWeightedSeparatorAnswer {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) : List WeightedSepSymbol :=
  weightedSepWrap (steinerUnaryBoundedSeparatorAnswer arcs (steinerWeightedCapacitySignedRows free ceiling supply rows)
    source target supply)

/-- The returned marker and ordered cut fit within the original paid arc stream and one symbol. -/
theorem steinerUnaryWeightedSeparatorAnswer_length_le {n : ℕ} (arcs free : List (Fin n × Fin n))
    (ceiling : List Bool) (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    (steinerUnaryWeightedSeparatorAnswer arcs free ceiling rows source target supply).length ≤
      (encodeSteinerUnaryCutRowStream arcs).length+1 := by
  let solved := steinerFlowAugmentations source target supply (steinerWeightedCapacitySignedRows free ceiling supply rows)
  have cutFits := steinerUnaryFlowCutAnswer_length_le arcs solved.1 source
  change (encodeSteinerUnaryCutRowStream (steinerResidualCutArcRows arcs (steinerResidualArcRows solved.1) source)).length ≤ _
    at cutFits
  unfold steinerUnaryWeightedSeparatorAnswer weightedSepWrap steinerUnaryBoundedSeparatorAnswer steinerBoundedSeparatorRows
  simp only [List.length_map]
  by_cases enough : (steinerFlowAugmentations source target supply (steinerWeightedCapacitySignedRows free ceiling supply rows)).2 = supply
  · simp only [enough,ite_true,List.length_nil,Nat.zero_le]
  · simp only [enough,ite_false,List.length_cons]
    exact Nat.add_le_add_right cutFits 1

private abbrev WeightedSepTable := steinerUnaryWeightedCapacityTableMachine
private abbrev WeightedSepCut := steinerUnaryBoundedSeparatorMachine
private instance : Fintype WeightedSepTable.Λ := WeightedSepTable.ΛFin
private instance : Fintype WeightedSepTable.σ := WeightedSepTable.σFin
private instance : Fintype WeightedSepCut.Λ := WeightedSepCut.ΛFin
private instance : Fintype WeightedSepCut.σ := WeightedSepCut.σFin

private inductive WeightedSepMove where
  | parkTable | feedTable | feedHeader
  deriving DecidableEq

private instance : Fintype WeightedSepMove where
  elems := {.parkTable,.feedTable,.feedHeader}
  complete := by intro part; cases part <;> simp

private inductive WeightedSepLabel where
  | header | move (part : WeightedSepMove) | done
  | table (label : WeightedSepTable.Λ) | cut (label : WeightedSepCut.Λ)
  deriving Fintype

private inductive WeightedSepPort where
  | input | table | request | answer | header | archive
  deriving DecidableEq

private def weightedSepSlot : WeightedSepPort → Fin 50
  | .input => 19
  | .table => 22
  | .request => 3
  | .answer => 0
  | .header => 48
  | .archive => 49

private abbrev WeightedSepRegister := Option WeightedSepSymbol × WeightedSepTable.σ × WeightedSepCut.σ
private abbrev WeightedSepCode := StackMachineTag.Program (Fin 50) WeightedSepSymbol WeightedSepLabel WeightedSepRegister

private def weightedSepInitial : WeightedSepRegister := (none,WeightedSepTable.initialState,WeightedSepCut.initialState)
private def weightedSepNext (label : WeightedSepLabel) : WeightedSepCode :=
  load (fun _ => weightedSepInitial) (goto fun _ => label)
private def weightedSepStop : WeightedSepCode := load (fun _ => weightedSepInitial) halt
private def weightedSepPop (port : WeightedSepPort) (rest : WeightedSepCode) : WeightedSepCode :=
  pop (weightedSepSlot port) (fun _ s => (s,WeightedSepTable.initialState,WeightedSepCut.initialState)) rest
private def weightedSepKeep (ports : List WeightedSepPort) (rest : WeightedSepCode) : WeightedSepCode :=
  ports.foldr (fun port code => push (weightedSepSlot port) (fun r => r.1.getD weightedSepMark) code) rest

private def weightedSepTableStart : WeightedSepLabel := .table WeightedSepTable.main
private def weightedSepCutStart : WeightedSepLabel := .cut WeightedSepCut.main

private def weightedSepSource : WeightedSepMove → WeightedSepPort
  | .parkTable => .table
  | .feedTable => .archive
  | .feedHeader => .header

private def weightedSepDestination : WeightedSepMove → List WeightedSepPort
  | .parkTable => [.archive]
  | .feedTable | .feedHeader => [.request]

private def weightedSepAfter : WeightedSepMove → Option WeightedSepLabel
  | .parkTable => some (.move .feedTable)
  | .feedTable => some (.move .feedHeader)
  | .feedHeader => some weightedSepCutStart

private def weightedSepTableTag :
    StackMachineTag WeightedSepSymbol WeightedSepSymbol WeightedSepTable.Λ WeightedSepLabel WeightedSepTable.σ WeightedSepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,WeightedSepCut.initialState)
  readRegister r := r.2.1
  writeLabel := .table
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def weightedSepCutTag :
    StackMachineTag SteinerGraphSeedStartSymbol WeightedSepSymbol WeightedSepCut.Λ WeightedSepLabel WeightedSepCut.σ WeightedSepRegister where
  writeSymbol := Sum.inr
  readSymbol
    | .inl () => none
    | .inr data => some data
  writeRegister r := (none,WeightedSepTable.initialState,r)
  readRegister r := r.2.2
  writeLabel := .cut
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def weightedSepSlots {k : ℕ} (fits : k ≤ 50) : Fin k ↪ Fin 50 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 50 → ℕ) same)

private def weightedSepTableSlots : Fin 23 ↪ Fin 50 := weightedSepSlots (by decide)
private def weightedSepCutSlots : Fin 48 ↪ Fin 50 := weightedSepSlots (by decide)

private def weightedSepProgram : WeightedSepLabel → WeightedSepCode
  | .header => weightedSepPop .input <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some weightedSepMark)) (weightedSepNext weightedSepTableStart)
          (weightedSepKeep [.header] (weightedSepNext .header)))
        weightedSepStop
  | .move part => weightedSepPop (weightedSepSource part) <|
      branch (fun r => r.1.isSome) (weightedSepKeep (weightedSepDestination part) (weightedSepNext (.move part)))
        ((weightedSepAfter part).elim weightedSepStop weightedSepNext)
  | .done => weightedSepStop
  | .table label => StackIndexEmbedding.statement weightedSepTableSlots
      (weightedSepTableTag.returningStatement (.move .parkTable) (WeightedSepTable.m label))
  | .cut label => StackIndexEmbedding.statement weightedSepCutSlots
      (weightedSepCutTag.returningStatement .done (WeightedSepCut.m label))

/-- Build and load the weighted capacities before running the exact native separator. -/
abbrev steinerUnaryWeightedSeparatorMachine : FinTM2 where
  K := Fin 50
  k₀ := 19
  k₁ := 0
  Γ _ := WeightedSepSymbol
  Λ := WeightedSepLabel
  main := .header
  σ := WeightedSepRegister
  initialState := weightedSepInitial
  m := weightedSepProgram

@[ext]
private structure WeightedSepWords where
  input : List WeightedSepSymbol := []
  table : List WeightedSepSymbol := []
  request : List WeightedSepSymbol := []
  answer : List WeightedSepSymbol := []
  savedHeader : List WeightedSepSymbol := []
  archive : List WeightedSepSymbol := []

private def weightedSepGet (words : WeightedSepWords) : WeightedSepPort → List WeightedSepSymbol
  | .input => words.input
  | .table => words.table
  | .request => words.request
  | .answer => words.answer
  | .header => words.savedHeader
  | .archive => words.archive

private def weightedSepPut (words : WeightedSepWords) (port : WeightedSepPort) (data : List WeightedSepSymbol) : WeightedSepWords :=
  match port with
  | .input => {words with input := data}
  | .table => {words with table := data}
  | .request => {words with request := data}
  | .answer => {words with answer := data}
  | .header => {words with savedHeader := data}
  | .archive => {words with archive := data}

private def weightedSepTapes (words : WeightedSepWords) (i : Fin 50) : List WeightedSepSymbol :=
  if i = 19 then words.input else if i = 22 then words.table else if i = 3 then words.request else if i = 0 then words.answer
  else if i = 48 then words.savedHeader else if i = 49 then words.archive else []

private def weightedSepCfg (label : Option WeightedSepLabel) (words : WeightedSepWords) : steinerUnaryWeightedSeparatorMachine.Cfg :=
  ⟨label,weightedSepInitial,weightedSepTapes words⟩

private abbrev WeightedSepRun (a b : steinerUnaryWeightedSeparatorMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedSeparatorMachine.step a (some b) time

private def weightedSepOne {a b : steinerUnaryWeightedSeparatorMachine.Cfg}
    (step : steinerUnaryWeightedSeparatorMachine.step a = some b) : WeightedSepRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def weightedSepThen {a b c : steinerUnaryWeightedSeparatorMachine.Cfg} {x y : ℕ}
    (first : WeightedSepRun a b x) (second : WeightedSepRun b c y) : WeightedSepRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def weightedSepWithin {a b : steinerUnaryWeightedSeparatorMachine.Cfg} {x y : ℕ}
    (run : WeightedSepRun a b x) (fits : x ≤ y) : WeightedSepRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem weightedSepTapeRead (words : WeightedSepWords) (port : WeightedSepPort) :
    weightedSepTapes words (weightedSepSlot port) = weightedSepGet words port := by
  cases port <;> rfl

private theorem weightedSepTapeWrite (words : WeightedSepWords) (port : WeightedSepPort) (data : List WeightedSepSymbol) :
    Function.update (weightedSepTapes words) (weightedSepSlot port) data =
      weightedSepTapes (weightedSepPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem weightedSepGetPut (words : WeightedSepWords) (port read : WeightedSepPort) (data : List WeightedSepSymbol) :
    weightedSepGet (weightedSepPut words port data) read = if read = port then data else weightedSepGet words read := by
  cases port <;> cases read <;> rfl

private theorem weightedSepPutPut (words : WeightedSepWords) (port : WeightedSepPort)
    (first second : List WeightedSepSymbol) :
    weightedSepPut (weightedSepPut words port first) port second = weightedSepPut words port second := by
  cases port <;> rfl

private theorem weightedSepWordsEq {a b : WeightedSepWords} (equal : ∀ port, weightedSepGet a port = weightedSepGet b port) :
    a = b :=
  WeightedSepWords.ext
    (equal .input) (equal .table) (equal .request) (equal .answer) (equal .header) (equal .archive)

private def weightedSepPrepend (ports : List WeightedSepPort) (data : List WeightedSepSymbol)
    (words : WeightedSepWords) : WeightedSepWords :=
  ports.foldl (fun ws port => weightedSepPut ws port (data++weightedSepGet ws port)) words

private theorem weightedSepPrependRead (ports : List WeightedSepPort) (unique : ports.Nodup)
    (data : List WeightedSepSymbol) (words : WeightedSepWords) (port : WeightedSepPort) :
    weightedSepGet (weightedSepPrepend ports data words) port =
      if port ∈ ports then data++weightedSepGet words port else weightedSepGet words port := by
  induction ports generalizing words with
  | nil => simp [weightedSepPrepend]
  | cons first rest ih =>
    let next := weightedSepPut words first (data++weightedSepGet words first)
    have separate := List.nodup_cons.mp unique
    change weightedSepGet (weightedSepPrepend rest data next) port =
      if port ∈ first::rest then data++weightedSepGet words port else weightedSepGet words port
    rw [ih separate.2,weightedSepGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem weightedSepPrependEmpty (ports : List WeightedSepPort) (unique : ports.Nodup) (words : WeightedSepWords) :
    weightedSepPrepend ports [] words = words := by
  apply weightedSepWordsEq
  intro port
  simp only [weightedSepPrependRead ports unique,List.nil_append,ite_self]

private theorem weightedSepPrependAppend (ports : List WeightedSepPort) (unique : ports.Nodup)
    (first second : List WeightedSepSymbol) (words : WeightedSepWords) :
    weightedSepPrepend ports first (weightedSepPrepend ports second words) = weightedSepPrepend ports (first++second) words := by
  apply weightedSepWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [weightedSepPrependRead ports unique,present,List.append_assoc]

private theorem weightedSepPrependWrite (ports : List WeightedSepPort) (unique : ports.Nodup)
    (part : WeightedSepPort) (apart : part ∉ ports) (prefixWord data : List WeightedSepSymbol) (words : WeightedSepWords) :
    weightedSepPrepend ports prefixWord (weightedSepPut words part data) =
      weightedSepPut (weightedSepPrepend ports prefixWord words) part data := by
  apply weightedSepWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [weightedSepPrependRead ports unique,weightedSepGetPut,apart]
  · simp [weightedSepPrependRead ports unique,weightedSepGetPut,same]

private theorem weightedSepKeepStepAux (ports : List WeightedSepPort) (symbol : WeightedSepSymbol)
    (rest : WeightedSepCode) (words : WeightedSepWords) :
    TM2.stepAux (weightedSepKeep ports rest)
        (some symbol,WeightedSepTable.initialState,WeightedSepCut.initialState)
        (weightedSepTapes words) =
      TM2.stepAux rest
        (some symbol,WeightedSepTable.initialState,WeightedSepCut.initialState)
        (weightedSepTapes (weightedSepPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (weightedSepKeep ports rest) _ (Function.update (weightedSepTapes words) (weightedSepSlot port)
        (symbol::weightedSepTapes words (weightedSepSlot port))) = _
    rw [weightedSepTapeRead,weightedSepTapeWrite]
    exact ih _

private theorem weightedSepMoveUnique (part : WeightedSepMove) : (weightedSepDestination part).Nodup := by
  cases part <;> decide +revert

private theorem weightedSepMoveApart (part : WeightedSepMove) : weightedSepSource part ∉ weightedSepDestination part := by
  cases part <;> decide +revert

private theorem weightedSepMoveOne (part : WeightedSepMove) (symbol : WeightedSepSymbol) (tail : List WeightedSepSymbol)
    (words : WeightedSepWords) :
    steinerUnaryWeightedSeparatorMachine.step
      (weightedSepCfg (some (.move part)) (weightedSepPut words (weightedSepSource part) (symbol::tail))) =
      some (weightedSepCfg (some (.move part))
        (weightedSepPut (weightedSepPrepend (weightedSepDestination part) [symbol] words) (weightedSepSource part) tail)) := by
  change some (TM2.stepAux (weightedSepProgram (.move part)) weightedSepInitial
    (weightedSepTapes (weightedSepPut words (weightedSepSource part) (symbol::tail)))) = _
  simp only [weightedSepProgram,weightedSepPop,TM2.stepAux,weightedSepTapeRead,weightedSepGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,weightedSepTapeWrite,weightedSepPutPut]
  rw [weightedSepKeepStepAux,weightedSepPrependWrite _ (weightedSepMoveUnique part) _ (weightedSepMoveApart part)]
  rfl

private theorem weightedSepMoveLast (part : WeightedSepMove) (words : WeightedSepWords) :
    steinerUnaryWeightedSeparatorMachine.step
      (weightedSepCfg (some (.move part)) (weightedSepPut words (weightedSepSource part) [])) =
      some (weightedSepCfg (weightedSepAfter part) (weightedSepPut words (weightedSepSource part) [])) := by
  change some (TM2.stepAux (weightedSepProgram (.move part)) weightedSepInitial
    (weightedSepTapes (weightedSepPut words (weightedSepSource part) []))) = _
  simp only [weightedSepProgram,weightedSepPop,TM2.stepAux,weightedSepTapeRead,weightedSepGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,weightedSepTapeWrite,weightedSepPutPut]
  cases weightedSepAfter part <;> rfl

private def weightedSepMove (part : WeightedSepMove) (word : List WeightedSepSymbol) (words : WeightedSepWords) :
    WeightedSepRun (weightedSepCfg (some (.move part)) (weightedSepPut words (weightedSepSource part) word))
      (weightedSepCfg (weightedSepAfter part) (weightedSepPut
        (weightedSepPrepend (weightedSepDestination part) word.reverse words) (weightedSepSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,weightedSepPrependEmpty _ (weightedSepMoveUnique part)]
    exact weightedSepOne (weightedSepMoveLast part words)
  | cons symbol word ih =>
    have first := weightedSepOne (weightedSepMoveOne part symbol word words)
    have all := weightedSepThen first (ih (weightedSepPrepend (weightedSepDestination part) [symbol] words))
    rw [weightedSepPrependAppend _ (weightedSepMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem weightedSepInit (word : List WeightedSepSymbol) :
    initList steinerUnaryWeightedSeparatorMachine word = weightedSepCfg (some .header) {input := word} := by
  apply congrArg (fun stk : Fin 50 → List WeightedSepSymbol =>
    (⟨some .header,weightedSepInitial,stk⟩ : steinerUnaryWeightedSeparatorMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem weightedSepHalt (word : List WeightedSepSymbol) :
    haltList steinerUnaryWeightedSeparatorMachine word = weightedSepCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 50 → List WeightedSepSymbol =>
    (⟨none,weightedSepInitial,stk⟩ : steinerUnaryWeightedSeparatorMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem weightedSepReadOne (symbol : WeightedSepSymbol) (tail : List WeightedSepSymbol)
    (words : WeightedSepWords) (different : symbol ≠ weightedSepMark) :
    steinerUnaryWeightedSeparatorMachine.step (weightedSepCfg (some .header) {words with input := symbol::tail}) =
      some (weightedSepCfg (some .header) {words with input := tail,savedHeader := symbol::words.savedHeader}) := by
  change some (TM2.stepAux (weightedSepProgram .header) weightedSepInitial
    (weightedSepTapes {words with input := symbol::tail})) = _
  simp only [weightedSepProgram,weightedSepPop,TM2.stepAux,weightedSepTapeRead,weightedSepGet,weightedSepTapeWrite,
    weightedSepPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.some.injEq,different,
    decide_false,Bool.cond_false]
  rw [weightedSepKeepStepAux]
  rfl

private theorem weightedSepEndPrefix (remaining : List WeightedSepSymbol) (words : WeightedSepWords) :
    steinerUnaryWeightedSeparatorMachine.step (weightedSepCfg (some .header) {words with input := weightedSepMark::remaining}) =
      some (weightedSepCfg (some weightedSepTableStart) {words with input := remaining}) := by
  change some (⟨some weightedSepTableStart,weightedSepInitial,Function.update
    (weightedSepTapes {words with input := weightedSepMark::remaining}) (weightedSepSlot .input) remaining⟩ :
    steinerUnaryWeightedSeparatorMachine.Cfg) = _
  rw [weightedSepTapeWrite]
  rfl

private def weightedSepScan (keys remaining : List WeightedSepSymbol) (words : WeightedSepWords)
    (safe : ∀ s ∈ keys, s ≠ weightedSepMark) :
    WeightedSepRun (weightedSepCfg (some .header) {words with input := keys++weightedSepMark::remaining})
      (weightedSepCfg (some weightedSepTableStart) {words with input := remaining,savedHeader := keys.reverse++words.savedHeader})
      (keys.length+1) := by
  induction keys generalizing words with
  | nil => exact weightedSepOne (weightedSepEndPrefix remaining words)
  | cons symbol keys ih =>
    have first := weightedSepOne (weightedSepReadOne symbol (keys++weightedSepMark::remaining) words
      (safe symbol List.mem_cons_self))
    have rest := ih {words with savedHeader := symbol::words.savedHeader}
      (fun s present => safe s (List.mem_cons_of_mem _ present))
    have both := weightedSepThen first rest
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    apply weightedSepWithin both
    omega

private def weightedSepPrepare (keys rounding : List WeightedSepSymbol) (safe : ∀ s ∈ keys, s ≠ weightedSepMark) :
    WeightedSepRun (initList steinerUnaryWeightedSeparatorMachine (keys++weightedSepMark::rounding))
      (weightedSepCfg (some weightedSepTableStart) {savedHeader := keys.reverse,input := rounding}) (keys.length+1) := by
  rw [weightedSepInit]
  simpa only [List.append_nil] using weightedSepScan keys rounding {} safe

private theorem weightedSepSafe (raw : List SteinerGraphSeedStartSymbol) :
    ∀ s ∈ weightedSepWrap raw, s ≠ weightedSepMark := by
  intro s present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private theorem weightedSepUnused (keys : List WeightedSepSymbol) (i : Fin 50) (below : i.val < 48) :
    weightedSepTapes {savedHeader := keys.reverse} i = [] := by
  have apart : i ≠ (48 : Fin 50) := by
    intro same
    rw [same] at below
    omega
  simp [weightedSepTapes,apart]

private theorem weightedSepBoundary {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 50) (below : ∀ i, (slot i).val < 48)
    (tag : StackMachineTag A WeightedSepSymbol L WeightedSepLabel R WeightedSepRegister) (returnTo label : WeightedSepLabel)
    (keys : List WeightedSepSymbol) (port : Fin k) (hostPort : WeightedSepPort) (agrees : slot port = weightedSepSlot hostPort)
    (data : List A) (cfg : TM2.Cfg (fun _ : Fin k => A) L R)
    (atLabel : (tag.returningConfiguration returnTo cfg).l = some label) (atRegister : tag.writeRegister cfg.var = weightedSepInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then data else []) :
    StackIndexEmbedding.mountedReturn slot tag returnTo (weightedSepTapes {savedHeader := keys.reverse}) cfg =
      weightedSepCfg (some label) (weightedSepPut {savedHeader := keys.reverse} hostPort (data.map tag.writeSymbol)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton slot tag returnTo _
    (fun i => weightedSepUnused keys _ (below i)) cfg port data label _ atLabel atRegister atTapes,agrees,weightedSepTapeWrite]
  rfl

private noncomputable def weightedSepRunTable (keys : List WeightedSepSymbol) {input output : List WeightedSepSymbol} {time : ℕ}
    (run : TM2OutputsInTime WeightedSepTable input (some output) time) :
    WeightedSepRun (weightedSepCfg (some weightedSepTableStart) {input := input,savedHeader := keys.reverse})
      (weightedSepCfg (some (.move .parkTable)) {table := output,savedHeader := keys.reverse}) time := by
  let ret : WeightedSepLabel := .move .parkTable
  have below (i : Fin 23) : (weightedSepTableSlots i).val < 48 := i.isLt.trans_le (by decide)
  have first := weightedSepBoundary weightedSepTableSlots below weightedSepTableTag ret weightedSepTableStart
    keys 19 .input rfl input (initList WeightedSepTable input) rfl rfl (fun _ => rfl)
  have last := weightedSepBoundary weightedSepTableSlots below weightedSepTableTag ret ret
    keys 22 .table rfl output (haltList WeightedSepTable output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run weightedSepTableSlots weightedSepTableTag ret
    (weightedSepTapes {savedHeader := keys.reverse}) (base := WeightedSepTable.m) (host := weightedSepProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  have inWord : input.map weightedSepTableTag.writeSymbol = input := List.map_id _
  have outWord : output.map weightedSepTableTag.writeSymbol = output := List.map_id _
  rw [inWord,outWord] at lifted
  exact lifted

private def weightedSepTransfer (keys table : List WeightedSepSymbol) :
    WeightedSepRun (weightedSepCfg (some (.move .parkTable)) {table := table,savedHeader := keys.reverse})
      (weightedSepCfg (some weightedSepCutStart) {request := keys++table}) (keys.length+2*table.length+3) := by
  have park := weightedSepMove .parkTable table {savedHeader := keys.reverse}
  have replay := weightedSepMove .feedTable table.reverse {savedHeader := keys.reverse}
  have query := weightedSepMove .feedHeader keys.reverse {request := table}
  simp only [weightedSepSource,weightedSepDestination,weightedSepAfter,weightedSepPut,weightedSepGet,weightedSepPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park replay query
  apply weightedSepWithin (weightedSepThen (weightedSepThen park replay) query)
  omega

private noncomputable def weightedSepRunCut {input output : List SteinerGraphSeedStartSymbol} {time : ℕ}
    (run : TM2OutputsInTime WeightedSepCut input (some output) time) :
    WeightedSepRun (weightedSepCfg (some weightedSepCutStart) {request := weightedSepWrap input})
      (haltList steinerUnaryWeightedSeparatorMachine (weightedSepWrap output)) (time+1) := by
  have below (i : Fin 48) : (weightedSepCutSlots i).val < 48 := i.isLt
  have first := weightedSepBoundary weightedSepCutSlots below weightedSepCutTag .done weightedSepCutStart
    [] 3 .request rfl input (initList WeightedSepCut input) rfl rfl (fun _ => rfl)
  have last := weightedSepBoundary weightedSepCutSlots below weightedSepCutTag .done .done
    [] 0 .answer rfl output (haltList WeightedSepCut output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run weightedSepCutSlots weightedSepCutTag .done
    (weightedSepTapes {}) (base := WeightedSepCut.m) (host := weightedSepProgram) (fun _ => rfl) run
  simp only [List.reverse_nil] at first last
  rw [first,last] at lifted
  have stop : WeightedSepRun (weightedSepCfg (some .done) {answer := weightedSepWrap output})
      (haltList steinerUnaryWeightedSeparatorMachine (weightedSepWrap output)) 1 := by
    rw [weightedSepHalt]
    exact weightedSepOne rfl
  exact weightedSepThen lifted stop

private theorem weightedSepClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b le
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

/-- All capacity rows fit within twice the original frame, including the separator header. -/
noncomputable def steinerUnaryWeightedSeparatorTime (size : ℕ) : ℕ :=
  steinerUnaryWeightedCapacityTableMachine_polytime.time.eval size+
    steinerUnaryBoundedSeparatorMachine_polytime.time.eval (2*size)+4*size+6

/-- The native weighted separator returns the exact marked optional cut. -/
noncomputable def steinerUnaryWeightedSeparatorMachine_run {n : ℕ} (arcs free : List (Fin n × Fin n)) (ceiling : List Bool)
    (rows : List (BinaryWeightedPairRow (Fin n))) (source target : Fin n) (supply : ℕ) :
    let inp := encodeSteinerUnaryWeightedSeparator arcs free ceiling rows source target supply
    TM2OutputsInTime steinerUnaryWeightedSeparatorMachine inp
      (some (steinerUnaryWeightedSeparatorAnswer arcs free ceiling rows source target supply))
      (steinerUnaryWeightedSeparatorTime inp.length) := by
  let H := weightedSepHeader arcs source target supply
  let A := weightedSepWrap H
  let I := encodeSteinerUnaryWeightedCapacityTable free ceiling supply rows
  let O := steinerUnaryWeightedCapacityTableAnswer free ceiling supply rows
  let signed := steinerWeightedCapacitySignedRows free ceiling supply rows
  let J := encodeSteinerUnaryBoundedSeparator arcs signed source target supply
  let K := steinerUnaryBoundedSeparatorAnswer arcs signed source target supply
  let X := (encodeSteinerUnaryWeightedSeparator arcs free ceiling rows source target supply).length
  let p := steinerUnaryWeightedCapacityTableMachine_polytime.time
  let q := steinerUnaryBoundedSeparatorMachine_polytime.time
  have size : X = A.length+I.length+1 := by
    change (A++weightedSepMark::I).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have tableBound : O.length ≤ 2*I.length := steinerUnaryWeightedCapacityTableAnswer_length_le free ceiling supply rows
  have shape : weightedSepWrap J = A++O := by
    change weightedSepWrap (encodeSteinerUnaryBoundedSeparator arcs signed source target supply) = _
    rw [weightedSepHeaderShape]
    simp only [weightedSepWrap,List.map_append]
    rfl
  have cutSize : J.length = A.length+O.length := by
    have equal := congrArg List.length shape
    simpa only [weightedSepWrap,List.length_map,List.length_append] using equal
  have pFits := weightedSepClockMono p (show I.length ≤ X by omega)
  have qFits := weightedSepClockMono q (show J.length ≤ 2*X by omega)
  change p.eval I.length ≤ p.eval X at pFits
  change q.eval J.length ≤ q.eval (2*X) at qFits
  have scan := weightedSepPrepare A I (weightedSepSafe H)
  have capacity := steinerUnaryWeightedCapacityTableMachine_polytime.outputsFun ⟨n,free,ceiling,supply,rows⟩
  change TM2OutputsInTime WeightedSepTable (I.map id) (some (O.map id)) (p.eval I.length) at capacity
  simp only [List.map_id] at capacity
  have runTable := weightedSepRunTable A capacity
  have bridge := weightedSepTransfer A O
  rw [← shape] at bridge
  have cut := steinerUnaryBoundedSeparatorMachine_polytime.outputsFun ⟨n,arcs,signed,source,target,supply⟩
  change TM2OutputsInTime WeightedSepCut (J.map id) (some (K.map id)) (q.eval J.length) at cut
  simp only [List.map_id] at cut
  have run := weightedSepThen (weightedSepThen (weightedSepThen scan runTable) bridge) (weightedSepRunCut cut)
  apply weightedSepWithin run
  change A.length+1+p.eval I.length+(A.length+2*O.length+3)+(q.eval J.length+1) ≤
    p.eval X+q.eval (2*X)+4*X+6
  omega

/-- The whole weighted violation query has a native polynomial in the supplied pair and demand frames. -/
noncomputable def steinerUnaryWeightedSeparatorMachine_polytime :
    TM2ComputableInPolyTime
      (fun inp : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List Bool ×
          List (BinaryWeightedPairRow (Fin n)) × Fin n × Fin n × ℕ =>
        match inp with
        | ⟨_,arcs,free,ceiling,rows,source,target,supply⟩ => encodeSteinerUnaryWeightedSeparator arcs free ceiling rows source target supply)
      id (fun inp => match inp with
        | ⟨_,arcs,free,ceiling,rows,source,target,supply⟩ => steinerUnaryWeightedSeparatorAnswer arcs free ceiling rows source target supply) where
  tm := steinerUnaryWeightedSeparatorMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryWeightedCapacityTableMachine_polytime.time+
    steinerUnaryBoundedSeparatorMachine_polytime.time.comp (Polynomial.C 2*Polynomial.X)+Polynomial.C 4*Polynomial.X+Polynomial.C 6
  outputsFun inp := by
    rcases inp with ⟨n,arcs,free,ceiling,rows,source,target,supply⟩
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,steinerUnaryWeightedSeparatorTime] using
      steinerUnaryWeightedSeparatorMachine_run arcs free ceiling rows source target supply

end OnlineReachabilityPreservers
