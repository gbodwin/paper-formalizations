import OnlineReachabilityPreservers.SteinerUnaryAugmentationsMachine
import OnlineReachabilityPreservers.SteinerUnaryFlowCutMachine

/-! Return an outgoing cut exactly when bounded residual augmentation falls short. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Run the prescribed augmentations. An insufficient count yields the ordered cut. -/
def steinerBoundedSeparatorRows {n : ℕ} (arcs : List (Fin n × Fin n)) (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) (supply : ℕ) : Option (List (Fin n × Fin n)) :=
  let solved := steinerFlowAugmentations source target supply rows
  if solved.2 = supply then none else some (steinerResidualCutArcRows arcs (steinerResidualArcRows solved.1) source)

/-- For any starting table, this is exactly the metered bounded augmentations and cut. -/
theorem steinerBoundedSeparatorRows_binary {n : ℕ} (arcs : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n) (supply : ℕ)
    (code : Fin n → List Bool) (injective : Function.Injective code) (width : ℕ) (bounded : ∀ v, (code v).length ≤ width) :
    let solved := (binaryUnitAugmentationsWithWork (code source) (code target) n supply (binaryEncodeCapacityFlowRows code rows)).1
    (if solved.2 = supply then none else some (binaryFlowCutWithWork (binaryEncodeArcs code arcs) solved.1 (code source) n).1) =
      (steinerBoundedSeparatorRows arcs rows source target supply).map (binaryEncodeArcs code) := by
  dsimp only
  rw [steinerFlowAugmentations_binary source target supply rows code injective width bounded]
  let out := steinerFlowAugmentations source target supply rows
  have cut := steinerFlowCutArcRows_binary arcs out.1 source code injective width bounded
  change (if out.2 = supply then none else
    some (binaryFlowCutWithWork (binaryEncodeArcs code arcs) (binaryEncodeCapacityFlowRows code out.1) (code source) n).1) = _
  rw [cut,steinerBoundedSeparatorRows]
  by_cases sent : out.2 = supply <;> simp only [out] at sent <;>
    simp only [out,sent,ite_true,ite_false,Option.map_none,Option.map_some]

/-- Form the signed frame for unsigned capacity words with a zero initial flow. -/
def steinerZeroFlowRows {A : Type} (capacities : List (A × List Bool)) : List (BinaryCapacityFlowRow A) :=
  capacities.map fun row => ⟨row.1,row.2,⟨false,[]⟩⟩

theorem steinerZeroFlowRows_binary {n : ℕ} (capacities : List ((Fin n × Fin n) × List Bool)) (code : Fin n → List Bool) :
    (zeroBinaryFlowRowsWithWork (binaryEncodeCapacityRows code capacities)).1 =
      binaryEncodeCapacityFlowRows code (steinerZeroFlowRows capacities) := by
  induction capacities with
  | nil => rfl
  | cons row capacities ih =>
    simp only [binaryEncodeCapacityRows,steinerZeroFlowRows,binaryEncodeCapacityFlowRows,List.map_cons,zeroBinaryFlowRowsWithWork]
    exact congrArg (fun tail => _::tail) ih

/-- With zero initial flow, the whole selected arc list matches the metered separator. -/
theorem steinerBoundedSeparatorRows_binary_zero {n : ℕ} (arcs : List (Fin n × Fin n))
    (capacities : List ((Fin n × Fin n) × List Bool)) (source target : Fin n) (supply : ℕ)
    (code : Fin n → List Bool) (injective : Function.Injective code) (width : ℕ) (bounded : ∀ v, (code v).length ≤ width) :
    (binaryFindLowCapacityOutgoingCutWithWork (binaryEncodeArcs code arcs) (binaryEncodeCapacityRows code capacities)
      (code source) (code target) n supply).1 =
      (steinerBoundedSeparatorRows arcs (steinerZeroFlowRows capacities) source target supply).map (binaryEncodeArcs code) := by
  have same := steinerBoundedSeparatorRows_binary arcs (steinerZeroFlowRows capacities) source target supply code injective width bounded
  unfold binaryFindLowCapacityOutgoingCutWithWork
  dsimp only
  rw [steinerZeroFlowRows_binary capacities code]
  let out := (binaryUnitAugmentationsWithWork (code source) (code target) n supply
    (binaryEncodeCapacityFlowRows code (steinerZeroFlowRows capacities))).1
  by_cases sent : out.2 = supply
  · simpa only [out,sent,ite_true] using same
  · simpa only [out,sent,ite_false] using same

private abbrev BoundedSepSymbol := SteinerGraphSeedStartSymbol
private abbrev BoundedSepAugment := steinerUnaryAugmentationsMachine
private abbrev BoundedSepCut := steinerUnaryFlowCutMachine
private instance : Fintype BoundedSepAugment.Λ := BoundedSepAugment.ΛFin
private instance : Fintype BoundedSepAugment.σ := BoundedSepAugment.σFin
private instance : Fintype BoundedSepCut.Λ := BoundedSepCut.ΛFin
private instance : Fintype BoundedSepCut.σ := BoundedSepCut.σFin

private def boundedSepTally : BoundedSepSymbol := steinerGraphSeedWordSymbol (some true)
private def boundedSepEnd : BoundedSepSymbol := steinerGraphSeedWordSymbol none
private def boundedSepMark : BoundedSepSymbol := Sum.inl ()
private def boundedSepKey (value : ℕ) : List BoundedSepSymbol := List.replicate value boundedSepTally++[boundedSepEnd]

/-- Supply source, original arc stream, unary supply, target and signed table. -/
def encodeSteinerUnaryBoundedSeparator {n : ℕ} (arcs : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n) (supply : ℕ) : List BoundedSepSymbol :=
  boundedSepKey source.val++(encodeSteinerUnaryCutRowStream arcs++boundedSepMark::
    (boundedSepKey supply++(boundedSepKey target.val++encodeSteinerUnaryResidualGraph rows)))

/-- A present cut has a leading marker, including when its arc list is empty. -/
def steinerUnaryBoundedSeparatorAnswer {n : ℕ} (arcs : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n) (supply : ℕ) : List BoundedSepSymbol :=
  match steinerBoundedSeparatorRows arcs rows source target supply with
  | none => []
  | some cut => boundedSepMark::encodeSteinerUnaryCutRowStream cut

private inductive BoundedSepKey where
  | source | supply | target
  deriving DecidableEq

private instance : Fintype BoundedSepKey where
  elems := {.source,.supply,.target}
  complete := by intro key; cases key <;> simp

private inductive BoundedSepMove where
  | copySource | restoreSource | feedPrefix
  | dropTable | dropOriginal | dropSource
  | dropBudget | archiveTable | feedTable | feedOriginal | feedSource
  deriving DecidableEq

private instance : Fintype BoundedSepMove where
  elems := {.copySource,.restoreSource,.feedPrefix,.dropTable,.dropOriginal,.dropSource,
    .dropBudget,.archiveTable,.feedTable,.feedOriginal,.feedSource}
  complete := by intro part; cases part <;> simp

private inductive BoundedSepLabel where
  | key (field : BoundedSepKey) | original | move (part : BoundedSepMove) | count | finish
  | augment (label : BoundedSepAugment.Λ) | cut (label : BoundedSepCut.Λ)
  deriving Fintype

private inductive BoundedSepPort where
  | input | answer | source | original | budget | prefix | spare
  deriving DecidableEq

private def boundedSepSlot : BoundedSepPort → Fin 48
  | .input => 3
  | .answer => 0
  | .source => 43
  | .original => 44
  | .budget => 45
  | .prefix => 46
  | .spare => 47

private abbrev BoundedSepRegister := Option BoundedSepSymbol × BoundedSepAugment.σ × BoundedSepCut.σ
private abbrev BoundedSepCode := StackMachineTag.Program (Fin 48) BoundedSepSymbol BoundedSepLabel BoundedSepRegister

private def boundedSepInitial : BoundedSepRegister := (none,BoundedSepAugment.initialState,BoundedSepCut.initialState)
private def boundedSepNext (label : BoundedSepLabel) : BoundedSepCode := load (fun _ => boundedSepInitial) (goto fun _ => label)
private def boundedSepStop : BoundedSepCode := load (fun _ => boundedSepInitial) halt
private def boundedSepPop (port : BoundedSepPort) (rest : BoundedSepCode) : BoundedSepCode :=
  pop (boundedSepSlot port) (fun _ word => (word,BoundedSepAugment.initialState,BoundedSepCut.initialState)) rest

private def boundedSepKeep (ports : List BoundedSepPort) (rest : BoundedSepCode) : BoundedSepCode :=
  ports.foldr (fun port code => push (boundedSepSlot port) (fun r => r.1.getD boundedSepEnd) code) rest

private def boundedSepAugmentStart : BoundedSepLabel := .augment BoundedSepAugment.main
private def boundedSepCutStart : BoundedSepLabel := .cut BoundedSepCut.main

private def boundedSepMoveFrom : BoundedSepMove → BoundedSepPort
  | .copySource | .dropSource | .feedSource => .source
  | .restoreSource | .feedTable => .spare
  | .feedPrefix => .prefix
  | .dropTable | .archiveTable => .answer
  | .dropOriginal | .feedOriginal => .original
  | .dropBudget => .budget

private def boundedSepMoveTo : BoundedSepMove → List BoundedSepPort
  | .copySource => [.input,.spare]
  | .restoreSource => [.source]
  | .feedPrefix | .feedTable | .feedOriginal | .feedSource => [.input]
  | .archiveTable => [.spare]
  | .dropTable | .dropOriginal | .dropSource | .dropBudget => []

private def boundedSepMoveNext : BoundedSepMove → Option BoundedSepLabel
  | .copySource => some (.move .restoreSource)
  | .restoreSource => some (.move .feedPrefix)
  | .feedPrefix => some boundedSepAugmentStart
  | .dropTable => some (.move .dropOriginal)
  | .dropOriginal => some (.move .dropSource)
  | .dropSource => none
  | .dropBudget => some (.move .archiveTable)
  | .archiveTable => some (.move .feedTable)
  | .feedTable => some (.move .feedOriginal)
  | .feedOriginal => some (.move .feedSource)
  | .feedSource => some boundedSepCutStart

private def boundedSepMovePrefix : BoundedSepMove → Option (BoundedSepPort × BoundedSepSymbol)
  | .feedTable => some (.input,boundedSepMark)
  | _ => none

private def boundedSepMoveEnd (part : BoundedSepMove) : BoundedSepCode :=
  let next := (boundedSepMoveNext part).elim boundedSepStop boundedSepNext
  (boundedSepMovePrefix part).elim next (fun (port,symbol) => push (boundedSepSlot port) (fun _ => symbol) next)

private def boundedSepAugmentTag :
    StackMachineTag BoundedSepSymbol BoundedSepSymbol BoundedSepAugment.Λ BoundedSepLabel BoundedSepAugment.σ BoundedSepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,BoundedSepCut.initialState)
  readRegister r := r.2.1
  writeLabel := .augment
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def boundedSepCutTag :
    StackMachineTag BoundedSepSymbol BoundedSepSymbol BoundedSepCut.Λ BoundedSepLabel BoundedSepCut.σ BoundedSepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,BoundedSepAugment.initialState,r)
  readRegister r := r.2.2
  writeLabel := .cut
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def boundedSepSlots {k : ℕ} (upper : k ≤ 48) : Fin k ↪ Fin 48 where
  toFun i := ⟨i.val,i.isLt.trans_le upper⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 48 → ℕ) same)

private def boundedSepAugmentSlots : Fin 42 ↪ Fin 48 := boundedSepSlots (by decide)
private def boundedSepCutSlots : Fin 43 ↪ Fin 48 := boundedSepSlots (by decide)

private def boundedSepAugmentCode : BoundedSepLabel →
    StackMachineTag.Program (Fin 42) BoundedSepSymbol BoundedSepLabel BoundedSepRegister
  | .augment label => boundedSepAugmentTag.returningStatement .count (BoundedSepAugment.m label)
  | _ => halt

private def boundedSepCutCode : BoundedSepLabel →
    StackMachineTag.Program (Fin 43) BoundedSepSymbol BoundedSepLabel BoundedSepRegister
  | .cut label => boundedSepCutTag.returningStatement .finish (BoundedSepCut.m label)
  | _ => halt

private def boundedSepAfterKey : BoundedSepKey → BoundedSepLabel
  | .source => .original
  | .supply => .key .target
  | .target => .move .copySource

private def boundedSepKeyTo (last : Bool) : BoundedSepKey → List BoundedSepPort
  | .source => [.source]
  | .supply => if last then [.prefix] else [.prefix,.budget]
  | .target => [.prefix]

private def boundedSepProgram : BoundedSepLabel → BoundedSepCode
  | .key field => boundedSepPop .input <|
      branch (fun r => decide (r.1 = some boundedSepEnd))
        (boundedSepKeep (boundedSepKeyTo true field) (boundedSepNext (boundedSepAfterKey field)))
        (boundedSepKeep (boundedSepKeyTo false field) (boundedSepNext (.key field)))
  | .original => boundedSepPop .input <|
      branch (fun r => decide (r.1 = some boundedSepMark)) (boundedSepNext (.key .supply))
        (boundedSepKeep [.original] (boundedSepNext .original))
  | .move part => boundedSepPop (boundedSepMoveFrom part) <|
      branch (fun r => r.1.isSome) (boundedSepKeep (boundedSepMoveTo part) (boundedSepNext (.move part))) (boundedSepMoveEnd part)
  | .count => boundedSepPop .answer <|
      branch (fun r => decide (r.1 = some boundedSepEnd))
        (boundedSepPop .budget <| branch (fun r => r.1.isSome)
          (boundedSepNext (.move .dropBudget)) (boundedSepNext (.move .dropTable)))
        (boundedSepPop .budget (boundedSepNext .count))
  | .augment label => StackIndexEmbedding.statement boundedSepAugmentSlots (boundedSepAugmentCode (.augment label))
  | .cut label => StackIndexEmbedding.statement boundedSepCutSlots (boundedSepCutCode (.cut label))
  | .finish => push (boundedSepSlot .answer) (fun _ => boundedSepMark) boundedSepStop

/-- Run the native bounded augmentations, compare the count, and run the native cut on failure. -/
abbrev steinerUnaryBoundedSeparatorMachine : FinTM2 where
  K := Fin 48
  k₀ := 3
  k₁ := 0
  Γ _ := BoundedSepSymbol
  Λ := BoundedSepLabel
  main := .key .source
  σ := BoundedSepRegister
  initialState := boundedSepInitial
  m := boundedSepProgram

@[ext]
private structure BoundedSepWords where
  input : List BoundedSepSymbol := []
  answer : List BoundedSepSymbol := []
  source : List BoundedSepSymbol := []
  original : List BoundedSepSymbol := []
  budget : List BoundedSepSymbol := []
  queryPrefix : List BoundedSepSymbol := []
  spare : List BoundedSepSymbol := []

private def boundedSepGet (words : BoundedSepWords) : BoundedSepPort → List BoundedSepSymbol
  | .input => words.input
  | .answer => words.answer
  | .source => words.source
  | .original => words.original
  | .budget => words.budget
  | .prefix => words.queryPrefix
  | .spare => words.spare

private def boundedSepPut (words : BoundedSepWords) (port : BoundedSepPort) (word : List BoundedSepSymbol) : BoundedSepWords :=
  match port with
  | .input => {words with input := word}
  | .answer => {words with answer := word}
  | .source => {words with source := word}
  | .original => {words with original := word}
  | .budget => {words with budget := word}
  | .prefix => {words with queryPrefix := word}
  | .spare => {words with spare := word}

private def boundedSepTapes (words : BoundedSepWords) (i : Fin 48) : List BoundedSepSymbol :=
  if i = 3 then words.input else if i = 0 then words.answer
  else if i = 43 then words.source else if i = 44 then words.original else if i = 45 then words.budget
  else if i = 46 then words.queryPrefix else if i = 47 then words.spare else []

private def boundedSepCfg (label : Option BoundedSepLabel) (words : BoundedSepWords) : steinerUnaryBoundedSeparatorMachine.Cfg :=
  ⟨label,boundedSepInitial,boundedSepTapes words⟩

private abbrev BoundedSepRun (a b : steinerUnaryBoundedSeparatorMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryBoundedSeparatorMachine.step a (some b) time

private def boundedSepOne {a b : steinerUnaryBoundedSeparatorMachine.Cfg}
    (step : steinerUnaryBoundedSeparatorMachine.step a = some b) : BoundedSepRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def boundedSepThen {a b c : steinerUnaryBoundedSeparatorMachine.Cfg} {x y : ℕ}
    (first : BoundedSepRun a b x) (second : BoundedSepRun b c y) : BoundedSepRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def boundedSepWithin {a b : steinerUnaryBoundedSeparatorMachine.Cfg} {x y : ℕ}
    (run : BoundedSepRun a b x) (fits : x ≤ y) : BoundedSepRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem boundedSepRead (words : BoundedSepWords) (port : BoundedSepPort) :
    boundedSepTapes words (boundedSepSlot port) = boundedSepGet words port := by
  cases port <;> rfl

private theorem boundedSepWrite (words : BoundedSepWords) (port : BoundedSepPort) (data : List BoundedSepSymbol) :
    Function.update (boundedSepTapes words) (boundedSepSlot port) data =
      boundedSepTapes (boundedSepPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem boundedSepGetPut (words : BoundedSepWords) (port read : BoundedSepPort) (data : List BoundedSepSymbol) :
    boundedSepGet (boundedSepPut words port data) read = if read = port then data else boundedSepGet words read := by
  cases port <;> cases read <;> rfl

private theorem boundedSepPutPut (words : BoundedSepWords) (port : BoundedSepPort)
    (first second : List BoundedSepSymbol) :
    boundedSepPut (boundedSepPut words port first) port second = boundedSepPut words port second := by
  cases port <;> rfl

private theorem boundedSepWordsEq {a b : BoundedSepWords} (equal : ∀ port, boundedSepGet a port = boundedSepGet b port) :
    a = b :=
  BoundedSepWords.ext (equal .input) (equal .answer) (equal .source) (equal .original) (equal .budget) (equal .prefix) (equal .spare)

private def boundedSepPrepend (ports : List BoundedSepPort) (data : List BoundedSepSymbol)
    (words : BoundedSepWords) : BoundedSepWords :=
  ports.foldl (fun ws port => boundedSepPut ws port (data++boundedSepGet ws port)) words

private theorem boundedSepPrependRead (ports : List BoundedSepPort) (unique : ports.Nodup)
    (data : List BoundedSepSymbol) (words : BoundedSepWords) (port : BoundedSepPort) :
    boundedSepGet (boundedSepPrepend ports data words) port =
      if port ∈ ports then data++boundedSepGet words port else boundedSepGet words port := by
  induction ports generalizing words with
  | nil => simp [boundedSepPrepend]
  | cons first rest ih =>
    let next := boundedSepPut words first (data++boundedSepGet words first)
    have separate := List.nodup_cons.mp unique
    change boundedSepGet (boundedSepPrepend rest data next) port =
      if port ∈ first::rest then data++boundedSepGet words port else boundedSepGet words port
    rw [ih separate.2,boundedSepGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem boundedSepPrependEmpty (ports : List BoundedSepPort) (unique : ports.Nodup) (words : BoundedSepWords) :
    boundedSepPrepend ports [] words = words := by
  apply boundedSepWordsEq
  intro port
  simp only [boundedSepPrependRead ports unique,List.nil_append,ite_self]

private theorem boundedSepPrependAppend (ports : List BoundedSepPort) (unique : ports.Nodup)
    (first second : List BoundedSepSymbol) (words : BoundedSepWords) :
    boundedSepPrepend ports first (boundedSepPrepend ports second words) = boundedSepPrepend ports (first++second) words := by
  apply boundedSepWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [boundedSepPrependRead ports unique,present,List.append_assoc]

private theorem boundedSepPrependWrite (ports : List BoundedSepPort) (unique : ports.Nodup)
    (part : BoundedSepPort) (apart : part ∉ ports) (prefixWord data : List BoundedSepSymbol) (words : BoundedSepWords) :
    boundedSepPrepend ports prefixWord (boundedSepPut words part data) =
      boundedSepPut (boundedSepPrepend ports prefixWord words) part data := by
  apply boundedSepWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [boundedSepPrependRead ports unique,boundedSepGetPut,apart]
  · simp [boundedSepPrependRead ports unique,boundedSepGetPut,same]

private theorem boundedSepKeepStepAux (ports : List BoundedSepPort) (symbol : BoundedSepSymbol)
    (rest : BoundedSepCode) (words : BoundedSepWords) :
    TM2.stepAux (boundedSepKeep ports rest)
        (some symbol,BoundedSepAugment.initialState,BoundedSepCut.initialState)
        (boundedSepTapes words) =
      TM2.stepAux rest
        (some symbol,BoundedSepAugment.initialState,BoundedSepCut.initialState)
        (boundedSepTapes (boundedSepPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (boundedSepKeep ports rest) _ (Function.update (boundedSepTapes words) (boundedSepSlot port)
        (symbol::boundedSepTapes words (boundedSepSlot port))) = _
    rw [boundedSepRead,boundedSepWrite]
    exact ih _

private theorem boundedSepMoveUnique (part : BoundedSepMove) : (boundedSepMoveTo part).Nodup := by
  cases part <;> decide

private theorem boundedSepMoveApart (part : BoundedSepMove) : boundedSepMoveFrom part ∉ boundedSepMoveTo part := by
  cases part <;> decide

private def boundedSepFinalWords (part : BoundedSepMove) (words : BoundedSepWords) : BoundedSepWords :=
  (boundedSepMovePrefix part).elim words fun (port,symbol) => boundedSepPut words port (symbol::boundedSepGet words port)

private theorem boundedSepMoveOne (part : BoundedSepMove) (symbol : BoundedSepSymbol) (tail : List BoundedSepSymbol)
    (words : BoundedSepWords) :
    steinerUnaryBoundedSeparatorMachine.step
      (boundedSepCfg (some (.move part)) (boundedSepPut words (boundedSepMoveFrom part) (symbol::tail))) =
      some (boundedSepCfg (some (.move part))
        (boundedSepPut (boundedSepPrepend (boundedSepMoveTo part) [symbol] words) (boundedSepMoveFrom part) tail)) := by
  change some (TM2.stepAux (boundedSepProgram (.move part)) boundedSepInitial
    (boundedSepTapes (boundedSepPut words (boundedSepMoveFrom part) (symbol::tail)))) = _
  simp only [boundedSepProgram,boundedSepPop,TM2.stepAux,boundedSepRead,boundedSepGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,boundedSepWrite,boundedSepPutPut]
  rw [boundedSepKeepStepAux,boundedSepPrependWrite _ (boundedSepMoveUnique part) _ (boundedSepMoveApart part)]
  rfl

private theorem boundedSepMoveLast (part : BoundedSepMove) (words : BoundedSepWords) :
    steinerUnaryBoundedSeparatorMachine.step
      (boundedSepCfg (some (.move part)) (boundedSepPut words (boundedSepMoveFrom part) [])) =
      some (boundedSepCfg (boundedSepMoveNext part) (boundedSepFinalWords part (boundedSepPut words (boundedSepMoveFrom part) []))) := by
  change some (TM2.stepAux (boundedSepProgram (.move part)) boundedSepInitial
    (boundedSepTapes (boundedSepPut words (boundedSepMoveFrom part) []))) = _
  simp only [boundedSepProgram,boundedSepPop,TM2.stepAux,boundedSepRead,boundedSepGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,boundedSepWrite,boundedSepPutPut]
  unfold boundedSepMoveEnd boundedSepFinalWords
  cases chosen : boundedSepMovePrefix part with
  | none => cases boundedSepMoveNext part <;> rfl
  | some pair =>
    obtain ⟨port,symbol⟩ := pair
    change some (TM2.stepAux ((boundedSepMoveNext part).elim boundedSepStop boundedSepNext) boundedSepInitial
      (Function.update _ _ _)) = _
    rw [boundedSepWrite]
    simp only [boundedSepRead]
    cases boundedSepMoveNext part <;> rfl

private def boundedSepMove (part : BoundedSepMove) (word : List BoundedSepSymbol) (words : BoundedSepWords) :
    BoundedSepRun (boundedSepCfg (some (.move part)) (boundedSepPut words (boundedSepMoveFrom part) word))
      (boundedSepCfg (boundedSepMoveNext part) (boundedSepFinalWords part (boundedSepPut
        (boundedSepPrepend (boundedSepMoveTo part) word.reverse words) (boundedSepMoveFrom part) []))) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,boundedSepPrependEmpty _ (boundedSepMoveUnique part)]
    exact boundedSepOne (boundedSepMoveLast part words)
  | cons symbol word ih =>
    have first := boundedSepOne (boundedSepMoveOne part symbol word words)
    have all := boundedSepThen first (ih (boundedSepPrepend (boundedSepMoveTo part) [symbol] words))
    rw [boundedSepPrependAppend _ (boundedSepMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem boundedSepKeySucc (value : ℕ) : boundedSepKey (value+1) = boundedSepTally::boundedSepKey value := by
  simp only [boundedSepKey,List.replicate_succ,List.cons_append]

private theorem boundedSepKeyLength (value : ℕ) : (boundedSepKey value).length = value+1 := by
  simp only [boundedSepKey,List.length_append,List.length_replicate,List.length_singleton]

private theorem boundedSepInit (word : List BoundedSepSymbol) :
    initList steinerUnaryBoundedSeparatorMachine word = boundedSepCfg (some (.key .source)) {input := word} := by
  apply congrArg (fun stk : Fin 48 → List BoundedSepSymbol =>
    (⟨some (.key .source),boundedSepInitial,stk⟩ : steinerUnaryBoundedSeparatorMachine.Cfg))
  funext i
  simp [steinerUnaryBoundedSeparatorMachine,boundedSepTapes]

private theorem boundedSepHalt (word : List BoundedSepSymbol) :
    haltList steinerUnaryBoundedSeparatorMachine word = boundedSepCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 48 → List BoundedSepSymbol =>
    (⟨none,boundedSepInitial,stk⟩ : steinerUnaryBoundedSeparatorMachine.Cfg))
  funext i
  by_cases out : i = 0
  · subst i; rfl
  · simp [steinerUnaryBoundedSeparatorMachine,boundedSepTapes,out]

private theorem boundedSepTally_ne : boundedSepTally ≠ boundedSepEnd := by decide

private theorem boundedSepKeyStep (field : BoundedSepKey) (last : Bool) (rest : List BoundedSepSymbol) (words : BoundedSepWords) :
    let symbol := if last then boundedSepEnd else boundedSepTally
    steinerUnaryBoundedSeparatorMachine.step (boundedSepCfg (some (.key field)) {words with input := symbol::rest}) =
      some (boundedSepCfg (some (if last then boundedSepAfterKey field else .key field))
        (boundedSepPrepend (boundedSepKeyTo last field) [symbol] {words with input := rest})) := by
  cases last with
  | false =>
    change some (TM2.stepAux (boundedSepProgram (.key field)) boundedSepInitial
      (boundedSepTapes {words with input := boundedSepTally::rest})) = _
    simp only [boundedSepProgram,boundedSepPop,TM2.stepAux,boundedSepRead,boundedSepGet,List.head?_cons,List.tail_cons,
      Option.some.injEq,boundedSepTally_ne,decide_false,Bool.cond_false,boundedSepWrite]
    rw [boundedSepKeepStepAux]
    rfl
  | true =>
    change some (TM2.stepAux (boundedSepProgram (.key field)) boundedSepInitial
      (boundedSepTapes {words with input := boundedSepEnd::rest})) = _
    simp only [boundedSepProgram,boundedSepPop,TM2.stepAux,boundedSepRead,boundedSepGet,List.head?_cons,List.tail_cons,
      decide_true,Bool.cond_true,boundedSepWrite]
    rw [boundedSepKeepStepAux]
    rfl

private def boundedSepKeyWords (field : BoundedSepKey) (value : ℕ) (rest : List BoundedSepSymbol) (words : BoundedSepWords) :
    BoundedSepWords :=
  let key := (boundedSepKey value).reverse
  match field with
  | .source => {words with input := rest,source := key++words.source}
  | .supply =>
    {words with
      input := rest
      queryPrefix := key++words.queryPrefix
      budget := (List.replicate value boundedSepTally).reverse++words.budget}
  | .target => {words with input := rest,queryPrefix := key++words.queryPrefix}

private def boundedSepReadKey (field : BoundedSepKey) (value : ℕ) (rest : List BoundedSepSymbol) (words : BoundedSepWords) :
    BoundedSepRun (boundedSepCfg (some (.key field)) {words with input := boundedSepKey value++rest})
      (boundedSepCfg (some (boundedSepAfterKey field)) (boundedSepKeyWords field value rest words)) (value+1) := by
  induction value generalizing words with
  | zero => cases field <;> exact boundedSepOne (boundedSepKeyStep _ true rest words)
  | succ value ih =>
    have step := boundedSepOne (boundedSepKeyStep field false (boundedSepKey value++rest) words)
    have tail := ih (boundedSepPrepend (boundedSepKeyTo false field) [boundedSepTally] words)
    cases field <;>
      simpa only [boundedSepKeyWords,boundedSepKeyTo,boundedSepPrepend,boundedSepPut,boundedSepGet,
        List.foldl_cons,List.foldl_nil,boundedSepKeySucc,List.replicate_succ,Bool.false_eq_true,ite_false,
        List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,Nat.add_comm] using
        boundedSepThen step tail

private theorem boundedSepOriginalMore (symbol : BoundedSepSymbol) (ordinary : symbol ≠ boundedSepMark)
    (rest : List BoundedSepSymbol) (words : BoundedSepWords) :
    steinerUnaryBoundedSeparatorMachine.step (boundedSepCfg (some .original) {words with input := symbol::rest}) =
      some (boundedSepCfg (some .original) {words with input := rest,original := symbol::words.original}) := by
  change some (TM2.stepAux (boundedSepProgram .original) boundedSepInitial
    (boundedSepTapes {words with input := symbol::rest})) = _
  simp only [boundedSepProgram,boundedSepPop,TM2.stepAux,boundedSepRead,boundedSepGet,List.head?_cons,List.tail_cons,
    Option.some.injEq,ordinary,decide_false,Bool.cond_false,boundedSepWrite,boundedSepKeep,List.foldr_cons,List.foldr_nil,
    Option.getD_some]
  rfl

private theorem boundedSepOriginalEnd (rest : List BoundedSepSymbol) (words : BoundedSepWords) :
    steinerUnaryBoundedSeparatorMachine.step (boundedSepCfg (some .original) {words with input := boundedSepMark::rest}) =
      some (boundedSepCfg (some (.key .supply)) {words with input := rest}) := by
  change some (⟨some (.key .supply),boundedSepInitial,Function.update
    (boundedSepTapes {words with input := boundedSepMark::rest}) (boundedSepSlot .input) rest⟩ :
    steinerUnaryBoundedSeparatorMachine.Cfg) = _
  rw [boundedSepWrite]
  rfl

private def boundedSepReadOriginal (arcs rest : List BoundedSepSymbol) (safe : boundedSepMark ∉ arcs) (words : BoundedSepWords) :
    BoundedSepRun (boundedSepCfg (some .original) {words with input := arcs++boundedSepMark::rest})
      (boundedSepCfg (some (.key .supply)) {words with input := rest,original := arcs.reverse++words.original}) (arcs.length+1) := by
  induction arcs generalizing words with
  | nil => exact boundedSepOne (boundedSepOriginalEnd rest words)
  | cons symbol arcs ih =>
    have ordinary : symbol ≠ boundedSepMark := fun eq => safe (eq ▸ List.mem_cons_self)
    have remaining : boundedSepMark ∉ arcs := fun inside => safe (List.mem_cons_of_mem _ inside)
    have step := boundedSepOne (boundedSepOriginalMore symbol ordinary (arcs++boundedSepMark::rest) words)
    have tail := ih remaining {words with original := symbol::words.original}
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm] using boundedSepThen step tail

private theorem boundedSepArcsSafe {n : ℕ} (arcs : List (Fin n × Fin n)) : boundedSepMark ∉ encodeSteinerUnaryCutRowStream arcs := by
  intro present
  obtain ⟨_,_,different⟩ := List.mem_map.mp present
  cases different

private def boundedSepFeedAugment (source keys arcs table budget : List BoundedSepSymbol) :
    BoundedSepRun (boundedSepCfg (some (.move .copySource))
        {input := table,source := source.reverse,original := arcs.reverse,budget := budget,queryPrefix := keys.reverse})
      (boundedSepCfg (some boundedSepAugmentStart)
        {input := keys++(source++table),source := source.reverse,original := arcs.reverse,budget := budget})
      (2*source.length+keys.length+3) := by
  let saved : BoundedSepWords := {original := arcs.reverse,budget := budget}
  have copySource := boundedSepMove .copySource source.reverse {saved with input := table,queryPrefix := keys.reverse}
  have restore := boundedSepMove .restoreSource source {saved with input := source++table,queryPrefix := keys.reverse}
  have feed := boundedSepMove .feedPrefix keys.reverse {saved with input := source++table,source := source.reverse}
  simp only [boundedSepMoveFrom,boundedSepMoveTo,boundedSepMoveNext,boundedSepMovePrefix,boundedSepFinalWords,
    Option.elim_none,boundedSepPut,boundedSepGet,boundedSepPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,
    List.reverse_reverse,List.length_reverse,saved] at copySource restore feed
  apply boundedSepWithin (boundedSepThen (boundedSepThen copySource restore) feed)
  omega

private def boundedSepPrepare (source supply target : ℕ) (arcs table : List BoundedSepSymbol) (safe : boundedSepMark ∉ arcs) :
    let S := boundedSepKey source
    let B := boundedSepKey supply
    let T := boundedSepKey target
    BoundedSepRun (initList steinerUnaryBoundedSeparatorMachine (S++(arcs++boundedSepMark::(B++(T++table)))))
      (boundedSepCfg (some boundedSepAugmentStart)
        {input := B++(T++(S++table)),source := S.reverse,original := arcs.reverse,budget := List.replicate supply boundedSepTally})
      (3*S.length+arcs.length+2*B.length+2*T.length+4) := by
  let S := boundedSepKey source
  let B := boundedSepKey supply
  let T := boundedSepKey target
  let meter := List.replicate supply boundedSepTally
  have readSource := boundedSepReadKey .source source (arcs++boundedSepMark::(B++(T++table))) {}
  have readArcs := boundedSepReadOriginal arcs (B++(T++table)) safe {source := S.reverse}
  have readSupply := boundedSepReadKey .supply supply (T++table) {source := S.reverse,original := arcs.reverse}
  have readTarget := boundedSepReadKey .target target table
    {source := S.reverse,original := arcs.reverse,budget := meter,queryPrefix := B.reverse}
  simp only [boundedSepKeyWords,boundedSepAfterKey,List.reverse_replicate,List.append_nil] at readSource readArcs readSupply readTarget
  have read := boundedSepThen (boundedSepThen (boundedSepThen readSource readArcs) readSupply) readTarget
  have feed := boundedSepFeedAugment S (B++T) arcs table meter
  simp only [List.reverse_append,List.append_assoc,List.length_append] at feed
  have all := boundedSepThen read feed
  dsimp only
  rw [boundedSepInit]
  apply boundedSepWithin all
  change source+1+(arcs.length+1)+(supply+1)+(target+1)+(2*S.length+(B.length+T.length)+3) ≤
    3*S.length+arcs.length+2*B.length+2*T.length+4
  simp only [S,B,T,boundedSepKeyLength]
  omega

private theorem boundedSepCountStep (last : Bool) (table budget : List BoundedSepSymbol) (words : BoundedSepWords) :
    let symbol := if last then boundedSepEnd else boundedSepTally
    let label : BoundedSepLabel :=
      if last then (if budget.isEmpty then .move .dropTable else .move .dropBudget) else .count
    steinerUnaryBoundedSeparatorMachine.step (boundedSepCfg (some .count) {words with answer := symbol::table,budget := budget}) =
      some (boundedSepCfg (some label) {words with answer := table,budget := budget.tail}) := by
  cases last <;> cases budget <;>
    change some (⟨some _,boundedSepInitial,Function.update (Function.update
      (boundedSepTapes {words with answer := _::table,budget := _}) (boundedSepSlot .answer) table)
      (boundedSepSlot .budget) _⟩ : steinerUnaryBoundedSeparatorMachine.Cfg) = _ <;>
    rw [boundedSepWrite,boundedSepWrite] <;>
    simp only [boundedSepRead,boundedSepPut,boundedSepGet,List.tail_nil,List.tail_cons,List.isEmpty_nil,List.isEmpty_cons,
      Bool.false_eq_true,ite_false,ite_true] <;>
    rw [boundedSepWrite] <;> rfl

private def boundedSepCount (sent supply : ℕ) (fits : sent ≤ supply) (table : List BoundedSepSymbol) (words : BoundedSepWords) :
    BoundedSepRun (boundedSepCfg (some .count) {words with answer := boundedSepKey sent++table,budget := List.replicate supply boundedSepTally})
      (boundedSepCfg (some (if sent = supply then .move .dropTable else .move .dropBudget))
        {words with answer := table,budget := List.replicate (supply-sent-1) boundedSepTally}) (sent+1) := by
  induction sent generalizing supply with
  | zero =>
    cases supply with
    | zero => exact boundedSepOne (boundedSepCountStep true table [] words)
    | succ supply =>
      have step := boundedSepOne (boundedSepCountStep true table (boundedSepTally::List.replicate supply boundedSepTally) words)
      have different : 0 ≠ supply+1 := by omega
      rw [ite_eq_right different]
      simpa only [boundedSepKey,List.replicate_zero,List.nil_append,List.singleton_append,List.replicate_succ,
        List.isEmpty_cons,List.tail_cons,Bool.false_eq_true,ite_false,ite_true,Nat.sub_zero,Nat.succ_sub_one] using step
  | succ sent ih =>
    cases supply with
    | zero => omega
    | succ supply =>
      have step := boundedSepOne (boundedSepCountStep false (boundedSepKey sent++table)
        (boundedSepTally::List.replicate supply boundedSepTally) words)
      have tail := ih supply (Nat.le_of_succ_le_succ fits)
      simpa only [boundedSepKeySucc,List.replicate_succ,List.cons_append,List.tail_cons,Bool.false_eq_true,ite_false,
        Nat.succ_sub_succ_eq_sub,Nat.succ.injEq,Nat.add_comm] using boundedSepThen step tail

private def boundedSepEnough (source arcs table : List BoundedSepSymbol) :
    BoundedSepRun (boundedSepCfg (some (.move .dropTable)) {answer := table,source := source.reverse,original := arcs.reverse})
      (haltList steinerUnaryBoundedSeparatorMachine []) (source.length+arcs.length+table.length+3) := by
  have dropTable := boundedSepMove .dropTable table {source := source.reverse,original := arcs.reverse}
  have dropArcs := boundedSepMove .dropOriginal arcs.reverse {source := source.reverse}
  have dropSource := boundedSepMove .dropSource source.reverse {}
  simp only [boundedSepMoveFrom,boundedSepMoveTo,boundedSepMoveNext,boundedSepMovePrefix,boundedSepFinalWords,
    Option.elim_none,boundedSepPut,boundedSepGet,boundedSepPrepend,List.foldl_nil,List.length_reverse] at dropTable dropArcs dropSource
  rw [boundedSepHalt]
  apply boundedSepWithin (boundedSepThen (boundedSepThen dropTable dropArcs) dropSource)
  omega

private def boundedSepFeedCut (source arcs table budget : List BoundedSepSymbol) :
    BoundedSepRun (boundedSepCfg (some (.move .dropBudget))
        {answer := table,source := source.reverse,original := arcs.reverse,budget := budget})
      (boundedSepCfg (some boundedSepCutStart) {input := source++(arcs++boundedSepMark::table)})
      (budget.length+2*table.length+source.length+arcs.length+5) := by
  let saved : BoundedSepWords := {source := source.reverse,original := arcs.reverse}
  have drop := boundedSepMove .dropBudget budget {saved with answer := table}
  have archive := boundedSepMove .archiveTable table saved
  have feedTable := boundedSepMove .feedTable table.reverse saved
  have feedArcs := boundedSepMove .feedOriginal arcs.reverse {input := boundedSepMark::table,source := source.reverse}
  have feedSource := boundedSepMove .feedSource source.reverse {input := arcs++boundedSepMark::table}
  simp only [boundedSepMoveFrom,boundedSepMoveTo,boundedSepMoveNext,boundedSepMovePrefix,boundedSepFinalWords,
    Option.elim_none,Option.elim_some,boundedSepPut,boundedSepGet,boundedSepPrepend,List.foldl_cons,List.foldl_nil,
    List.append_nil,List.reverse_reverse,List.length_reverse,saved] at drop archive feedTable feedArcs feedSource
  apply boundedSepWithin (boundedSepThen (boundedSepThen (boundedSepThen (boundedSepThen drop archive) feedTable) feedArcs) feedSource)
  omega

private def boundedSepExtras (source arcs budget : List BoundedSepSymbol) : BoundedSepWords :=
  {source := source,original := arcs,budget := budget}

private theorem boundedSepExtraBelow (source arcs budget : List BoundedSepSymbol) (i : Fin 48) (below : i.val < 43) :
    boundedSepTapes (boundedSepExtras source arcs budget) i = [] := by
  have apart (j : Fin 48) (above : 43 ≤ j.val) : i ≠ j := by
    intro same; subst j; omega
  simp only [boundedSepTapes,boundedSepExtras,apart 43 (by decide),apart 44 (by decide),apart 45 (by decide),
    apart 46 (by decide),apart 47 (by decide),ite_false,ite_self]

private noncomputable def boundedSepMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 48)
    (tag : StackMachineTag BoundedSepSymbol BoundedSepSymbol L BoundedSepLabel R BoundedSepRegister)
    (returnTo : BoundedSepLabel) (source arcs budget : List BoundedSepSymbol)
    (c : Turing.TM2.Cfg (fun _ : Fin k => BoundedSepSymbol) L R) : steinerUnaryBoundedSeparatorMachine.Cfg :=
  StackIndexEmbedding.configuration slot (boundedSepTapes (boundedSepExtras source arcs budget)) (tag.returningConfiguration returnTo c)

private noncomputable def boundedSepMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 48)
    (tag : StackMachineTag BoundedSepSymbol BoundedSepSymbol L BoundedSepLabel R BoundedSepRegister)
    (returnTo : BoundedSepLabel) (source arcs budget : List BoundedSepSymbol)
    (base : L → StackMachineTag.Program (Fin k) BoundedSepSymbol L R)
    (code : BoundedSepLabel → StackMachineTag.Program (Fin k) BoundedSepSymbol BoundedSepLabel BoundedSepRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, boundedSepProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => BoundedSepSymbol) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    BoundedSepRun (boundedSepMounted slot tag returnTo source arcs budget a) (boundedSepMounted slot tag returnTo source arcs budget b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => BoundedSepSymbol) L R} (step : TM2.step base c = some d) :
      steinerUnaryBoundedSeparatorMachine.step (boundedSepMounted slot tag returnTo source arcs budget c) =
        some (boundedSepMounted slot tag returnTo source arcs budget d) := by
    have ret := tag.step_embedded_return returnTo tagged step
    have lift := StackIndexEmbedding.step_on slot (base := code) (boundedSepTapes (boundedSepExtras source arcs budget))
      (tag.returningConfiguration returnTo c)
    rw [ret] at lift
    rcases c with ⟨label,r,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lift
      rw [← mounted l] at lift
      exact lift
  have trace := iterate_map_some (boundedSepMounted slot tag returnTo source arcs budget) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem boundedSepMountedTapes {k : ℕ} (slot : Fin k ↪ Fin 48) (below : ∀ i, (slot i).val < 43)
    (port : Fin k) (word source arcs budget : List BoundedSepSymbol) (active : Fin k → List BoundedSepSymbol)
    (shape : ∀ i, active i = if i = port then word else []) :
    StackIndexEmbedding.tapesAt slot active (boundedSepTapes (boundedSepExtras source arcs budget)) =
      Function.update (boundedSepTapes (boundedSepExtras source arcs budget)) (slot port) word := by
  funext i
  by_cases used : ∃ j, slot j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = port
    · subst j; simp
    · rw [Function.update_of_ne (slot.injective.ne equal),ite_eq_right equal,boundedSepExtraBelow _ _ _ _ (below j)]
  · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem boundedSepBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 48) (below : ∀ i, (slot i).val < 43)
    (tag : StackMachineTag BoundedSepSymbol BoundedSepSymbol L BoundedSepLabel R BoundedSepRegister) (returnTo label : BoundedSepLabel)
    (source arcs budget : List BoundedSepSymbol) (words : BoundedSepWords) (port : Fin k) (word : List BoundedSepSymbol)
    (c : Turing.TM2.Cfg (fun _ : Fin k => BoundedSepSymbol) L R)
    (labelEq : (tag.returningConfiguration returnTo c).l = some label) (registerEq : tag.writeRegister c.var = boundedSepInitial)
    (tapesEq : ∀ i, (c.stk i).map tag.writeSymbol = if i = port then word else [])
    (wordAt : Function.update (boundedSepTapes (boundedSepExtras source arcs budget)) (slot port) word = boundedSepTapes words) :
    boundedSepMounted slot tag returnTo source arcs budget c = boundedSepCfg (some label) words := by
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (boundedSepTapes (boundedSepExtras source arcs budget))⟩ :
    steinerUnaryBoundedSeparatorMachine.Cfg) = _
  rw [labelEq,registerEq,boundedSepMountedTapes slot below port word source arcs budget _ tapesEq,wordAt]
  rfl

private noncomputable def boundedSepAugmentRun (source arcs budget : List BoundedSepSymbol)
    {input output : List BoundedSepSymbol} {time : ℕ} (run : TM2OutputsInTime BoundedSepAugment input (some output) time) :
    BoundedSepRun (boundedSepCfg (some boundedSepAugmentStart) {boundedSepExtras source arcs budget with input := input})
      (boundedSepCfg (some .count) {boundedSepExtras source arcs budget with answer := output}) time := by
  let saved := boundedSepExtras source arcs budget
  have below (i : Fin 42) : (boundedSepAugmentSlots i).val < 43 := i.isLt.trans_le (by decide)
  have beginAugment := boundedSepBoundary boundedSepAugmentSlots below boundedSepAugmentTag .count boundedSepAugmentStart
    source arcs budget {saved with input := input} 3 input (initList BoundedSepAugment input) rfl rfl (by
      intro i
      change ((initList BoundedSepAugment input).stk i).map id = _
      rw [List.map_id]
      rfl) (boundedSepWrite saved .input input)
  have done := boundedSepBoundary boundedSepAugmentSlots below boundedSepAugmentTag .count .count
    source arcs budget {saved with answer := output} 0 output (haltList BoundedSepAugment output) rfl rfl (by
      intro i
      change ((haltList BoundedSepAugment output).stk i).map id = _
      rw [List.map_id]
      rfl) (boundedSepWrite saved .answer output)
  have lifted := boundedSepMountRun boundedSepAugmentSlots boundedSepAugmentTag .count source arcs budget BoundedSepAugment.m
    boundedSepAugmentCode (fun _ => rfl) (fun _ => rfl) run
  rw [beginAugment,done] at lifted
  exact lifted

private theorem boundedSepFinish (output : List BoundedSepSymbol) :
    steinerUnaryBoundedSeparatorMachine.step (boundedSepCfg (some .finish) {answer := output}) =
      some (haltList steinerUnaryBoundedSeparatorMachine (boundedSepMark::output)) := by
  rw [boundedSepHalt]
  change some (⟨none,boundedSepInitial,Function.update (boundedSepTapes {answer := output})
    (boundedSepSlot .answer) (boundedSepMark::output)⟩ : steinerUnaryBoundedSeparatorMachine.Cfg) = _
  rw [boundedSepWrite]
  rfl

private noncomputable def boundedSepCutRun {input output : List BoundedSepSymbol} {time : ℕ}
    (run : TM2OutputsInTime BoundedSepCut input (some output) time) :
    BoundedSepRun (boundedSepCfg (some boundedSepCutStart) {input := input})
      (haltList steinerUnaryBoundedSeparatorMachine (boundedSepMark::output)) (time+1) := by
  have below (i : Fin 43) : (boundedSepCutSlots i).val < 43 := i.isLt
  have beginCut := boundedSepBoundary boundedSepCutSlots below boundedSepCutTag .finish boundedSepCutStart
    [] [] [] {input := input} 3 input (initList BoundedSepCut input) rfl rfl (by
      intro i
      change ((initList BoundedSepCut input).stk i).map id = _
      rw [List.map_id]
      rfl) (boundedSepWrite {} .input input)
  have done := boundedSepBoundary boundedSepCutSlots below boundedSepCutTag .finish .finish
    [] [] [] {answer := output} 0 output (haltList BoundedSepCut output) rfl rfl (by
      intro i
      change ((haltList BoundedSepCut output).stk i).map id = _
      rw [List.map_id]
      rfl) (boundedSepWrite {} .answer output)
  have lifted := boundedSepMountRun boundedSepCutSlots boundedSepCutTag .finish [] [] [] BoundedSepCut.m
    boundedSepCutCode (fun _ => rfl) (fun _ => rfl) run
  rw [beginCut,done] at lifted
  exact boundedSepThen lifted (boundedSepOne (boundedSepFinish output))

private theorem boundedSepEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- The unmarked answer means the required count was reached. A marked word is the exact cut. -/
theorem steinerUnaryBoundedSeparatorAnswer_count {n : ℕ} (arcs : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n) (supply : ℕ) :
    let out := steinerFlowAugmentations source target supply rows
    steinerUnaryBoundedSeparatorAnswer arcs rows source target supply =
      if out.2 = supply then [] else boundedSepMark::steinerUnaryFlowCutAnswer arcs out.1 source := by
  dsimp only
  rw [steinerUnaryBoundedSeparatorAnswer,steinerBoundedSeparatorRows]
  by_cases enough : (steinerFlowAugmentations source target supply rows).2 = supply
  · simp only [enough,ite_true]
  · simp only [enough,ite_false,steinerUnaryFlowCutAnswer,steinerUnaryCutRowsAnswer]

/-- The original input bounds the augmented table size as well as both native calls. -/
noncomputable def steinerUnaryBoundedSeparatorTime (size : ℕ) : ℕ :=
  let maximum := size+size*size
  steinerUnaryAugmentationsMachine_polytime.time.eval size+
    steinerUnaryFlowCutMachine_polytime.time.eval (maximum+2*size+1)+8*size+2*maximum+15

/-- The successful-count branch and the marked cut branch both halt in the original-frame bound. -/
noncomputable def steinerUnaryBoundedSeparatorMachine_run {n : ℕ} (arcs : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n) (supply : ℕ) :
    let input := encodeSteinerUnaryBoundedSeparator arcs rows source target supply
    TM2OutputsInTime steinerUnaryBoundedSeparatorMachine input (some (steinerUnaryBoundedSeparatorAnswer arcs rows source target supply))
      (steinerUnaryBoundedSeparatorTime input.length) := by
  let I := encodeSteinerUnaryBoundedSeparator arcs rows source target supply
  let X := I.length
  let M := X+X*X
  let S := boundedSepKey source.val
  let A := encodeSteinerUnaryCutRowStream arcs
  let B := boundedSepKey supply
  let T := boundedSepKey target.val
  let F := encodeSteinerUnaryResidualGraph rows
  let U := encodeSteinerUnaryAugmentations supply rows source target
  let out := steinerFlowAugmentations source target supply rows
  let sent := out.2
  let R := encodeSteinerUnaryResidualGraph out.1
  let fuel := List.replicate supply boundedSepTally
  let remain := List.replicate (supply-sent-1) boundedSepTally
  let p := steinerUnaryAugmentationsMachine_polytime.time
  let q := steinerUnaryFlowCutMachine_polytime.time
  have usize : U = B++(T++(S++F)) := by
    change boundedSepKey supply++encodeSteinerUnaryAugmentOnce rows source target = _
    rw [encodeSteinerUnaryAugmentOnce_eq]
    simp only [B,T,S,F,boundedSepKey,boundedSepEnd,boundedSepTally,encodeSteinerUnaryRoundPriorVector,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.map_replicate,List.map_singleton,List.append_assoc]
    rfl
  have size : X = S.length+A.length+B.length+T.length+F.length+1 := by
    change (S++(A++boundedSepMark::(B++(T++F)))).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have supplyLength : B.length = supply+1 := boundedSepKeyLength supply
  have supplyFits : supply ≤ X := by omega
  have flowFits : F.length ≤ X := by omega
  have augFits : U.length ≤ X := by rw [usize]; simp only [List.length_append]; omega
  have rowFits : rows.length ≤ X := (encodeSteinerUnaryResidualGraph_rows_le rows).trans flowFits
  have growth := Nat.mul_le_mul supplyFits rowFits
  obtain ⟨tableBound,sentFits⟩ := steinerFlowAugmentations_output_bounds supply rows source target
  change R.length ≤ F.length+supply*rows.length at tableBound
  change sent ≤ supply at sentFits
  have tableFits : R.length ≤ M := by change R.length ≤ X+X*X; omega
  have countFits := sentFits.trans supplyFits
  have leftFits : remain.length ≤ X := by
    simp only [remain,List.length_replicate]
    omega
  have augClock := boundedSepEvalMono p augFits
  change p.eval U.length ≤ p.eval X at augClock
  have prepare := boundedSepPrepare source.val supply target.val A F (boundedSepArcsSafe arcs)
  have phase : BoundedSepRun (initList steinerUnaryBoundedSeparatorMachine I)
      (boundedSepCfg (some boundedSepAugmentStart) {input := U,source := S.reverse,original := A.reverse,budget := fuel})
      (3*S.length+A.length+2*B.length+2*T.length+4) := by
    rw [usize]
    exact prepare
  have augment := steinerUnaryAugmentationsMachine_polytime.outputsFun ⟨n,supply,rows,source,target⟩
  change TM2OutputsInTime BoundedSepAugment (U.map id) (some ((boundedSepKey sent++R).map id)) (p.eval U.length) at augment
  simp only [List.map_id] at augment
  have solve := boundedSepAugmentRun S.reverse A.reverse fuel augment
  have compare := boundedSepCount sent supply sentFits R {source := S.reverse,original := A.reverse}
  have solved := boundedSepThen phase solve
  change TM2OutputsInTime steinerUnaryBoundedSeparatorMachine I
    (some (steinerUnaryBoundedSeparatorAnswer arcs rows source target supply)) (steinerUnaryBoundedSeparatorTime X)
  rw [steinerUnaryBoundedSeparatorAnswer_count]
  change TM2OutputsInTime steinerUnaryBoundedSeparatorMachine I
    (some (if sent = supply then [] else boundedSepMark::steinerUnaryFlowCutAnswer arcs out.1 source)) (steinerUnaryBoundedSeparatorTime X)
  by_cases enough : sent = supply
  · have emptyBudget : supply-sent-1 = 0 := by omega
    rw [ite_eq_left enough,emptyBudget,List.replicate_zero] at compare
    rw [ite_eq_left enough]
    have all := boundedSepThen (boundedSepThen solved compare) (boundedSepEnough S A R)
    apply boundedSepWithin all
    change 3*S.length+A.length+2*B.length+2*T.length+4+p.eval U.length+(sent+1)+(S.length+A.length+R.length+3) ≤
      p.eval X+q.eval (M+2*X+1)+8*X+2*M+15
    omega
  · let Q := encodeSteinerUnaryFlowCut arcs out.1 source
    have shape : Q = S++(A++boundedSepMark::R) := rfl
    have cutFits : Q.length ≤ M+2*X+1 := by
      rw [shape,List.length_append,List.length_append,List.length_cons]
      omega
    have cutClock := boundedSepEvalMono q cutFits
    change q.eval Q.length ≤ q.eval (M+2*X+1) at cutClock
    rw [ite_eq_right enough] at compare ⊢
    have feed := boundedSepFeedCut S A R remain
    rw [← shape] at feed
    have cut := steinerUnaryFlowCutMachine_polytime.outputsFun ⟨n,arcs,out.1,source⟩
    change TM2OutputsInTime BoundedSepCut (Q.map id) (some ((steinerUnaryFlowCutAnswer arcs out.1 source).map id)) (q.eval Q.length) at cut
    simp only [List.map_id] at cut
    have all := boundedSepThen (boundedSepThen (boundedSepThen solved compare) feed) (boundedSepCutRun cut)
    apply boundedSepWithin all
    change 3*S.length+A.length+2*B.length+2*T.length+4+p.eval U.length+(sent+1)+
      (remain.length+2*R.length+S.length+A.length+5)+(q.eval Q.length+1) ≤
      p.eval X+q.eval (M+2*X+1)+8*X+2*M+15
    omega

/-- One transition polynomial for the native bounded separator in its original raw frame. -/
noncomputable def steinerUnaryBoundedSeparatorMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (BinaryCapacityFlowRow (Fin n × Fin n)) × Fin n × Fin n × ℕ =>
        encodeSteinerUnaryBoundedSeparator input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2.1 input.2.2.2.2.2)
      id (fun input => steinerUnaryBoundedSeparatorAnswer input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2.1 input.2.2.2.2.2) where
  tm := steinerUnaryBoundedSeparatorMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let maximum := (Polynomial.X : Polynomial ℕ)+Polynomial.X*Polynomial.X
    steinerUnaryAugmentationsMachine_polytime.time+
      steinerUnaryFlowCutMachine_polytime.time.comp (maximum+Polynomial.C 2*Polynomial.X+Polynomial.C 1)+
      Polynomial.C 8*Polynomial.X+Polynomial.C 2*maximum+Polynomial.C 15
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryBoundedSeparatorTime] using
      steinerUnaryBoundedSeparatorMachine_run input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2.1 input.2.2.2.2.2

/-- The usual zero-flow input of the separator uses the same verified machine and transition bound. -/
noncomputable def steinerUnaryZeroSeparatorMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List ((Fin n × Fin n) × List Bool) × Fin n × Fin n × ℕ =>
        encodeSteinerUnaryBoundedSeparator input.2.1 (steinerZeroFlowRows input.2.2.1) input.2.2.2.1 input.2.2.2.2.1 input.2.2.2.2.2)
      id (fun input => steinerUnaryBoundedSeparatorAnswer input.2.1 (steinerZeroFlowRows input.2.2.1)
        input.2.2.2.1 input.2.2.2.2.1 input.2.2.2.2.2) where
  tm := steinerUnaryBoundedSeparatorMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryBoundedSeparatorMachine_polytime.time
  outputsFun input := steinerUnaryBoundedSeparatorMachine_polytime.outputsFun
    ⟨input.1,input.2.1,steinerZeroFlowRows input.2.2.1,input.2.2.2.1,input.2.2.2.2.1,input.2.2.2.2.2⟩

end OnlineReachabilityPreservers
