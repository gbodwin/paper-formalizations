import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestSeedPositionBatchMachine

/-! Join native base and history-rank computations into one exact seed query frame. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The early seed dimensions and coordinates accompany one ordered history label stream. -/
structure SteinerForestSeedQueryInput where
  base : SteinerForestSeedBaseInput
  sideBlock : ℕ
  labels : List ℕ
  deriving DecidableEq

private abbrev SeedQuerySymbol := SteinerSeedLowCellLookupSymbol
private abbrev SeedQueryBase := steinerUnaryForestSeedBaseMachine
private abbrev SeedQueryRanks := steinerUnaryHistoryRankScanMachine
private abbrev SeedQueryBatch := steinerUnaryForestSeedPositionBatchMachine

private def seedQueryRawDivider : SeedQuerySymbol := steinerForestSeedPositionRankWire (Sum.inl ())
private def seedQueryDivider : SeedQuerySymbol := steinerSeedLowCellLookupQueryDivider
private def seedQueryTally : SeedQuerySymbol := steinerForestSeedPositionRankWire (Sum.inr (some true))
private def seedQueryTallies (count : ℕ) : List SeedQuerySymbol := List.replicate count seedQueryTally

private def seedQueryBaseWrite : SteinerForestSeedBaseSymbol → SeedQuerySymbol
  | .inl mark => .inl mark
  | .inr bit => steinerForestSeedPositionRankWire (.inr (some bit))

private def seedQueryBaseRead : SeedQuerySymbol → Option SteinerForestSeedBaseSymbol
  | .inl mark => some (.inl mark)
  | .inr raw => (steinerSeedWordSymbol? raw).join.map Sum.inr

private def seedQueryRanksRead : SeedQuerySymbol → Option (Unit ⊕ Option Bool)
  | .inl _ => none
  | .inr raw => if raw = steinerGraphSeedEarlyDivider then some (.inl ()) else (steinerSeedWordSymbol? raw).map Sum.inr

private def seedQueryBaseWord (input : SteinerForestSeedQueryInput) : List SeedQuerySymbol :=
  (encodeSteinerUnaryForestSeedBase input.base).map seedQueryBaseWrite

private def seedQueryRanksWord (h : ℕ) (input : SteinerForestSeedQueryInput) : List SeedQuerySymbol :=
  (encodeSteinerUnaryHistoryRankScan input.base.vertices h input.labels).map steinerForestSeedPositionRankWire

private def seedQuerySideWord (input : SteinerForestSeedQueryInput) : List SeedQuerySymbol :=
  seedQueryTallies input.sideBlock++[seedQueryRawDivider]

/-- The base, history stream, and side offset are separately framed for the three native stages. -/
def encodeSteinerUnaryForestSeedQuery (h : ℕ) (input : SteinerForestSeedQueryInput) : List SteinerSeedLowCellLookupSymbol :=
  seedQueryBaseWord input++seedQueryDivider::(seedQueryRanksWord h input++seedQueryDivider::seedQuerySideWord input)

/-- The final wire is the complete address prefix for the root gate and its nonroot history. -/
def steinerUnaryForestSeedQueryAnswer (h : ℕ) (input : SteinerForestSeedQueryInput) : List SteinerSeedLowCellLookupSymbol :=
  steinerUnaryForestSeedPositionBatchAnswer (steinerForestSeedBaseValue input.base) input.sideBlock
    (steinerHistoryPrefixRanks input.base.vertices h input.labels)

/-- With the original dimensions and history, the native query prefix uses the exact seed coordinates. -/
theorem steinerUnaryForestSeedQueryAnswer_original {n : ℕ} (h : ℕ) (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    let base : SteinerForestSeedBaseInput := ⟨n,heightLexBlockCount n h,(forestScale G h).log2+1,trial.val,root.val,tier.val⟩
    let input : SteinerForestSeedQueryInput := ⟨base,heightLexBlockCount n h*(if side then 1 else 0),node.val.map Fin.val⟩
    steinerUnaryForestSeedQueryAnswer h input = encodeSteinerSeedLowCellLookupAddresses (steinerForestTierSeedPositions h G trial root tier side node) := by
  simp only [steinerUnaryForestSeedQueryAnswer,steinerUnaryForestSeedPositionBatchAnswer,steinerForestSeedPositionBatch_original]

private instance : Fintype SeedQueryBase.Λ := SeedQueryBase.ΛFin
private instance : Fintype SeedQueryBase.σ := SeedQueryBase.σFin
private instance : Fintype SeedQueryRanks.Λ := SeedQueryRanks.ΛFin
private instance : Fintype SeedQueryRanks.σ := SeedQueryRanks.σFin
private instance : Fintype SeedQueryBatch.Λ := SeedQueryBatch.ΛFin
private instance : Fintype SeedQueryBatch.σ := SeedQueryBatch.σFin

private inductive SeedQueryMove where
  | saveBase | feedBase | archiveBase | saveRanks | feedRanks | saveSide | feedSide | feedOffset
  deriving DecidableEq

private instance : Fintype SeedQueryMove where
  elems := {.saveBase,.feedBase,.archiveBase,.saveRanks,.feedRanks,.saveSide,.feedSide,.feedOffset}
  complete phase := by cases phase <;> decide

private inductive SeedQueryLabel where
  | move (phase : SeedQueryMove) | base (label : SeedQueryBase.Λ) | ranks (label : SeedQueryRanks.Λ)
  | batch (label : SeedQueryBatch.Λ) | finish
  deriving Fintype

private abbrev SeedQueryRegister := Option SeedQuerySymbol × SeedQueryBase.σ × SeedQueryRanks.σ × SeedQueryBatch.σ
private abbrev SeedQueryCode := StackMachineTag.Program (Fin 20) SeedQuerySymbol SeedQueryLabel SeedQueryRegister
private def seedQueryRegister (seen : Option SeedQuerySymbol) : SeedQueryRegister :=
  (seen,SeedQueryBase.initialState,SeedQueryRanks.initialState,SeedQueryBatch.initialState)
private def seedQueryInitial := seedQueryRegister none
private def seedQueryBaseLabel : SeedQueryLabel := .base SeedQueryBase.main
private def seedQueryRanksLabel : SeedQueryLabel := .ranks SeedQueryRanks.main
private def seedQueryBatchLabel : SeedQueryLabel := .batch SeedQueryBatch.main

private def seedQueryBaseSlots : Fin 8 ↪ Fin 20 := Fin.castLEEmb (by decide)
private def seedQueryRanksSlots : Fin 17 ↪ Fin 20 := Fin.castLEEmb (by decide)
private def seedQueryBatchSlots : Fin 4 ↪ Fin 20 := (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 20) 16).toEmbedding

private def seedQueryBaseTag : StackMachineTag SteinerForestSeedBaseSymbol SeedQuerySymbol SeedQueryBase.Λ SeedQueryLabel
    SeedQueryBase.σ SeedQueryRegister where
  writeSymbol := seedQueryBaseWrite
  readSymbol := seedQueryBaseRead
  writeRegister r := (none,r,SeedQueryRanks.initialState,SeedQueryBatch.initialState)
  readRegister r := r.2.1
  writeLabel := .base
  read_written_symbol symbol := by cases symbol <;> rfl
  read_written_register _ := rfl

private def seedQueryRanksTag : StackMachineTag (Unit ⊕ Option Bool) SeedQuerySymbol SeedQueryRanks.Λ SeedQueryLabel
    SeedQueryRanks.σ SeedQueryRegister where
  writeSymbol := steinerForestSeedPositionRankWire
  readSymbol := seedQueryRanksRead
  writeRegister r := (none,SeedQueryBase.initialState,r,SeedQueryBatch.initialState)
  readRegister r := r.2.2.1
  writeLabel := .ranks
  read_written_symbol symbol := by
    cases symbol with
    | inl mark => cases mark; rfl
    | inr word => rfl
  read_written_register _ := rfl

private def seedQueryBatchTag : StackMachineTag SeedQuerySymbol SeedQuerySymbol SeedQueryBatch.Λ SeedQueryLabel
    SeedQueryBatch.σ SeedQueryRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,SeedQueryBase.initialState,SeedQueryRanks.initialState,r)
  readRegister r := r.2.2.2
  writeLabel := .batch
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedQueryTransfer (source destination : Fin 20) (apart : source ≠ destination)
    (delimiter : Option SeedQuerySymbol) (insert : List SeedQuerySymbol) (phase : SeedQueryMove) (after : SeedQueryLabel) :
    StackPrefixMove (Fin 20) SeedQuerySymbol SeedQueryLabel SeedQueryRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := some after
  initial := seedQueryInitial
  record := seedQueryRegister
  read := Prod.fst
  read_record _ := rfl

private def seedQueryMove : SeedQueryMove → StackPrefixMove (Fin 20) SeedQuerySymbol SeedQueryLabel SeedQueryRegister
  | .saveBase => seedQueryTransfer 17 18 (by decide) (some seedQueryDivider) [] .saveBase (.move .feedBase)
  | .feedBase => seedQueryTransfer 18 7 (by decide) none [] .feedBase seedQueryBaseLabel
  | .archiveBase => seedQueryTransfer 4 19 (by decide) none [] .archiveBase (.move .saveRanks)
  | .saveRanks => seedQueryTransfer 17 18 (by decide) (some seedQueryDivider) [] .saveRanks (.move .feedRanks)
  | .feedRanks => seedQueryTransfer 18 0 (by decide) none [] .feedRanks seedQueryRanksLabel
  | .saveSide => seedQueryTransfer 17 18 (by decide) none [] .saveSide (.move .feedSide)
  | .feedSide => seedQueryTransfer 18 16 (by decide) none [seedQueryRawDivider] .feedSide (.move .feedOffset)
  | .feedOffset => seedQueryTransfer 19 16 (by decide) none [] .feedOffset seedQueryBatchLabel

private def seedQueryProgram : SeedQueryLabel → SeedQueryCode
  | .move phase => (seedQueryMove phase).code
  | .base label => StackIndexEmbedding.statement seedQueryBaseSlots
      (seedQueryBaseTag.returningStatement (.move .archiveBase) (SeedQueryBase.m label))
  | .ranks label => StackIndexEmbedding.statement seedQueryRanksSlots
      (seedQueryRanksTag.returningStatement (.move .saveSide) (SeedQueryRanks.m label))
  | .batch label => StackIndexEmbedding.statement seedQueryBatchSlots
      (seedQueryBatchTag.returningStatement .finish (SeedQueryBatch.m label))
  | .finish => halt

/-- Mount the arithmetic, rank scan, and ordered address emitter on one native machine. -/
abbrev steinerUnaryForestSeedQueryMachine : FinTM2 where
  K := Fin 20
  k₀ := 17
  k₁ := 16
  Γ _ := SeedQuerySymbol
  Λ := SeedQueryLabel
  σ := SeedQueryRegister
  m := seedQueryProgram
  main := .move .saveBase
  initialState := seedQueryInitial

private def seedQueryTapes (fields : List (Fin 20 × List SeedQuerySymbol)) : Fin 20 → List SeedQuerySymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def seedQueryCfg (label : Option SeedQueryLabel) (fields : List (Fin 20 × List SeedQuerySymbol)) :
    steinerUnaryForestSeedQueryMachine.Cfg := ⟨label,seedQueryInitial,seedQueryTapes fields⟩

private abbrev SeedQueryRun (a b : steinerUnaryForestSeedQueryMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestSeedQueryMachine.step a (some b) time

private def seedQueryThen {a b c : steinerUnaryForestSeedQueryMachine.Cfg} {x y : ℕ}
    (first : SeedQueryRun a b x) (last : SeedQueryRun b c y) : SeedQueryRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def seedQuerySplit (phase : SeedQueryMove) (word tail : List SeedQuerySymbol)
    (before after : List (Fin 20 × List SeedQuerySymbol)) (delimiter : (seedQueryMove phase).delimiter = some seedQueryDivider)
    (clean : seedQueryDivider ∉ word) (input : seedQueryTapes before (seedQueryMove phase).source = word++seedQueryDivider::tail)
    (ends : (seedQueryMove phase).afterTapes word (seedQueryDivider::tail) (seedQueryTapes before) = seedQueryTapes after)
    (init : (seedQueryMove phase).initial = seedQueryInitial) (start : (seedQueryMove phase).again = .move phase) :
    SeedQueryRun (seedQueryCfg (some (.move phase)) before) (seedQueryCfg (seedQueryMove phase).after after) (word.length+1) := by
  let part := seedQueryMove phase
  have allowed (symbol : SeedQuerySymbol) (member : symbol ∈ word) : part.accept (some symbol) = true := by
    have distinct : symbol ≠ seedQueryDivider := fun same => clean (same ▸ member)
    simp [part,StackPrefixMove.accept,delimiter,distinct]
  have stop : part.accept (seedQueryDivider::tail).head? = false := by simp [part,StackPrefixMove.accept,delimiter]
  have on : seedQueryProgram part.again = part.code := by rw [show part.again = .move phase from start]; rfl
  have run := part.run (host := seedQueryProgram) on word (seedQueryDivider::tail) (seedQueryTapes before) input allowed stop
  rw [show part.afterTapes _ _ _ = _ from ends,show part.initial = _ from init,show part.again = _ from start] at run
  exact run

private def seedQueryMoveAll (phase : SeedQueryMove) (word : List SeedQuerySymbol)
    (before after : List (Fin 20 × List SeedQuerySymbol)) (delimiter : (seedQueryMove phase).delimiter = none)
    (input : seedQueryTapes before (seedQueryMove phase).source = word)
    (ends : (seedQueryMove phase).afterTapes word [] (seedQueryTapes before) = seedQueryTapes after)
    (init : (seedQueryMove phase).initial = seedQueryInitial) (start : (seedQueryMove phase).again = .move phase) :
    SeedQueryRun (seedQueryCfg (some (.move phase)) before) (seedQueryCfg (seedQueryMove phase).after after) (word.length+1) := by
  let part := seedQueryMove phase
  have on : seedQueryProgram part.again = part.code := by rw [show part.again = .move phase from start]; rfl
  have run := part.runAll (host := seedQueryProgram) on word (seedQueryTapes before) input delimiter
  rw [show part.afterTapes _ _ _ = _ from ends,show part.initial = _ from init,show part.again = _ from start] at run
  exact run

private def seedQueryRootWord (input : SteinerForestSeedQueryInput) : List SeedQuerySymbol :=
  seedQueryTallies (steinerForestSeedBaseValue input.base)

private def seedQueryRankReply (h : ℕ) (input : SteinerForestSeedQueryInput) : List SeedQuerySymbol :=
  (steinerUnaryHistoryRankScanAnswer input.base.vertices h input.labels).map steinerForestSeedPositionRankWire

private def seedQueryBatchInput (h : ℕ) (input : SteinerForestSeedQueryInput) : List SeedQuerySymbol :=
  encodeSteinerUnaryForestSeedPositionBatch (steinerForestSeedBaseValue input.base) input.sideBlock
    (steinerHistoryPrefixRanks input.base.vertices h input.labels)

private theorem seedQueryBaseShape (input : SteinerForestSeedQueryInput) :
    (steinerUnaryForestSeedBaseAnswer input.base).map seedQueryBaseWrite = seedQueryRootWord input := by
  change (List.replicate _ (Sum.inr true : SteinerForestSeedBaseSymbol)).map seedQueryBaseWrite = _
  rw [List.map_replicate]
  rfl

private theorem seedQueryBatchShape (h : ℕ) (input : SteinerForestSeedQueryInput) : seedQueryBatchInput h input =
    seedQueryRootWord input++seedQueryRawDivider::(seedQuerySideWord input++seedQueryRankReply h input) := by
  simp only [seedQueryBatchInput,encodeSteinerUnaryForestSeedPositionBatch,seedQueryRootWord,seedQuerySideWord,
    seedQueryRankReply,steinerUnaryHistoryRankScanAnswer,List.append_assoc,List.singleton_append]
  rfl

private theorem seedQueryBaseClean (input : SteinerForestSeedQueryInput) : seedQueryDivider ∉ seedQueryBaseWord input := by
  intro present
  obtain ⟨symbol,_,same⟩ := List.mem_map.mp present
  cases symbol <;> cases same

private theorem seedQueryRanksClean (h : ℕ) (input : SteinerForestSeedQueryInput) : seedQueryDivider ∉ seedQueryRanksWord h input := by
  intro present
  obtain ⟨symbol,_,same⟩ := List.mem_map.mp present
  cases symbol <;> cases same

private def seedQueryPrepareBase (h : ℕ) (input : SteinerForestSeedQueryInput) :
    let tail := seedQueryRanksWord h input++seedQueryDivider::seedQuerySideWord input
    SeedQueryRun (seedQueryCfg (some (.move .saveBase)) [(17,encodeSteinerUnaryForestSeedQuery h input)])
      (seedQueryCfg (some seedQueryBaseLabel) [(7,seedQueryBaseWord input),(17,tail)]) ((seedQueryBaseWord input).length*2+2) := by
  let word := seedQueryBaseWord input
  let tail := seedQueryRanksWord h input++seedQueryDivider::seedQuerySideWord input
  let before : List (Fin 20 × List SeedQuerySymbol) := [(17,word++seedQueryDivider::tail)]
  let saved : List (Fin 20 × List SeedQuerySymbol) := [(17,tail),(18,word.reverse)]
  let ready : List (Fin 20 × List SeedQuerySymbol) := [(7,word),(17,tail)]
  have save := seedQuerySplit .saveBase word tail before saved rfl (seedQueryBaseClean input) rfl (by
      change Function.update (Function.update (seedQueryTapes before) (18 : Fin 20) ([]++word.reverse++[])) 17 tail = _
      rw [List.nil_append,List.append_nil]
      funext slot; fin_cases slot <;> rfl) rfl rfl
  have feed := seedQueryMoveAll .feedBase word.reverse saved ready rfl rfl (by
      change Function.update (Function.update (seedQueryTapes saved) (7 : Fin 20) ([]++word.reverse.reverse++[])) 18 [] = _
      rw [List.nil_append,List.reverse_reverse,List.append_nil]
      funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := seedQueryThen save feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change word.length+1+(word.reverse.length+1) ≤ word.length*2+2
  simp only [List.length_reverse]
  omega

private noncomputable def seedQueryRunBase (input : SteinerForestSeedQueryInput) (live : List SeedQuerySymbol) :
    let raw := encodeSteinerUnaryForestSeedBase input.base
    SeedQueryRun (seedQueryCfg (some seedQueryBaseLabel) [(7,seedQueryBaseWord input),(17,live)])
      (seedQueryCfg (some (.move .archiveBase)) [(4,seedQueryRootWord input),(17,live)])
      (steinerUnaryForestSeedBaseClock.eval raw.length) := by
  let raw := encodeSteinerUnaryForestSeedBase input.base
  let out := steinerUnaryForestSeedBaseAnswer input.base
  let passive := seedQueryTapes [(17,live)]
  let returned := SeedQueryLabel.move SeedQueryMove.archiveBase
  have spare (slot : Fin 8) : passive (seedQueryBaseSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton seedQueryBaseSlots seedQueryBaseTag returned passive spare
    (initList SeedQueryBase raw) 7 raw seedQueryBaseLabel seedQueryInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton seedQueryBaseSlots seedQueryBaseTag returned passive spare
    (haltList SeedQueryBase out) 4 out returned seedQueryInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run seedQueryBaseSlots seedQueryBaseTag returned passive
    (base := SeedQueryBase.m) (host := seedQueryProgram) (fun _ => rfl) (steinerUnaryForestSeedBaseMachine_run input.base)
  rw [entered,left] at run
  change SeedQueryRun (seedQueryCfg (some seedQueryBaseLabel) [(7,seedQueryBaseWord input),(17,live)])
    (seedQueryCfg (some (.move .archiveBase)) [(4,out.map seedQueryBaseWrite),(17,live)]) _ at run
  rw [show out.map seedQueryBaseWrite = seedQueryRootWord input from seedQueryBaseShape input] at run
  exact run

private def seedQueryPrepareRanks (h : ℕ) (input : SteinerForestSeedQueryInput) :
    let word := seedQueryRanksWord h input
    let tail := seedQuerySideWord input
    let base := seedQueryRootWord input
    SeedQueryRun (seedQueryCfg (some (.move .archiveBase)) [(4,base),(17,word++seedQueryDivider::tail)])
      (seedQueryCfg (some seedQueryRanksLabel) [(0,word),(17,tail),(19,base)]) (base.length+2*word.length+3) := by
  let word := seedQueryRanksWord h input
  let tail := seedQuerySideWord input
  let base := seedQueryRootWord input
  let before : List (Fin 20 × List SeedQuerySymbol) := [(4,base),(17,word++seedQueryDivider::tail)]
  let archived : List (Fin 20 × List SeedQuerySymbol) := [(17,word++seedQueryDivider::tail),(19,base)]
  let saved : List (Fin 20 × List SeedQuerySymbol) := [(17,tail),(18,word.reverse),(19,base)]
  let ready : List (Fin 20 × List SeedQuerySymbol) := [(0,word),(17,tail),(19,base)]
  have reversed : base.reverse = base := by simp only [base,seedQueryRootWord,seedQueryTallies,List.reverse_replicate]
  have archive := seedQueryMoveAll .archiveBase base before archived rfl rfl (by
      change Function.update (Function.update (seedQueryTapes before) (19 : Fin 20) ([]++base.reverse++[])) 4 [] = _
      rw [List.nil_append,List.append_nil,reversed]
      funext slot; fin_cases slot <;> rfl) rfl rfl
  have save := seedQuerySplit .saveRanks word tail archived saved rfl (seedQueryRanksClean h input) rfl (by
      change Function.update (Function.update (seedQueryTapes archived) (18 : Fin 20) ([]++word.reverse++[])) 17 tail = _
      rw [List.nil_append,List.append_nil]
      funext slot; fin_cases slot <;> rfl) rfl rfl
  have feed := seedQueryMoveAll .feedRanks word.reverse saved ready rfl rfl (by
      change Function.update (Function.update (seedQueryTapes saved) (0 : Fin 20) ([]++word.reverse.reverse++[])) 18 [] = _
      rw [List.nil_append,List.append_nil,List.reverse_reverse]
      funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := seedQueryThen (seedQueryThen archive save) feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change base.length+1+(word.length+1)+(word.reverse.length+1) ≤ base.length+2*word.length+3
  simp only [List.length_reverse]
  omega

private noncomputable def seedQueryRunRanks (h : ℕ) (input : SteinerForestSeedQueryInput) :
    let raw := encodeSteinerUnaryHistoryRankScan input.base.vertices h input.labels
    let base := seedQueryRootWord input
    let side := seedQuerySideWord input
    SeedQueryRun (seedQueryCfg (some seedQueryRanksLabel) [(0,seedQueryRanksWord h input),(17,side),(19,base)])
      (seedQueryCfg (some (.move .saveSide)) [(16,seedQueryRankReply h input),(17,side),(19,base)])
      ((steinerUnaryHistoryRankScanClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryHistoryRankScan input.base.vertices h input.labels
  let output := steinerUnaryHistoryRankScanAnswer input.base.vertices h input.labels
  let base := seedQueryRootWord input
  let side := seedQuerySideWord input
  let passive := seedQueryTapes [(17,side),(19,base)]
  let returned := SeedQueryLabel.move SeedQueryMove.saveSide
  have spare (slot : Fin 17) : passive (seedQueryRanksSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton seedQueryRanksSlots seedQueryRanksTag returned passive spare
    (initList SeedQueryRanks raw) 0 raw seedQueryRanksLabel seedQueryInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton seedQueryRanksSlots seedQueryRanksTag returned passive spare
    (haltList SeedQueryRanks output) 16 output returned seedQueryInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run seedQueryRanksSlots seedQueryRanksTag returned passive
    (base := SeedQueryRanks.m) (host := seedQueryProgram) (fun _ => rfl)
    (steinerUnaryHistoryRankScanMachine_run input.base.vertices h input.labels)
  rw [entered,left] at run
  exact run

private def seedQueryPrepareBatch (h : ℕ) (input : SteinerForestSeedQueryInput) :
    let rank := seedQueryRankReply h input
    let side := seedQuerySideWord input
    let base := seedQueryRootWord input
    SeedQueryRun (seedQueryCfg (some (.move .saveSide)) [(16,rank),(17,side),(19,base)])
      (seedQueryCfg (some seedQueryBatchLabel) [(16,seedQueryBatchInput h input)]) (base.length+2*side.length+3) := by
  let rank := seedQueryRankReply h input
  let side := seedQuerySideWord input
  let base := seedQueryRootWord input
  let body := seedQueryRawDivider::(side++rank)
  let before : List (Fin 20 × List SeedQuerySymbol) := [(16,rank),(17,side),(19,base)]
  let saved : List (Fin 20 × List SeedQuerySymbol) := [(16,rank),(18,side.reverse),(19,base)]
  let restored : List (Fin 20 × List SeedQuerySymbol) := [(16,body),(19,base)]
  let after : List (Fin 20 × List SeedQuerySymbol) := [(16,base++body)]
  have reversible : base.reverse = base := by simp only [base,seedQueryRootWord,seedQueryTallies,List.reverse_replicate]
  have save := seedQueryMoveAll .saveSide side before saved rfl rfl (by
      change Function.update (Function.update (seedQueryTapes before) (18 : Fin 20) ([]++side.reverse++[])) 17 [] = _
      rw [List.nil_append,List.append_nil]
      funext slot; fin_cases slot <;> rfl) rfl rfl
  have feedSide := seedQueryMoveAll .feedSide side.reverse saved restored rfl rfl (by
      change Function.update (Function.update (seedQueryTapes saved) (16 : Fin 20) ([seedQueryRawDivider]++side.reverse.reverse++rank)) 18 [] = _
      rw [List.reverse_reverse,List.append_assoc,List.singleton_append]
      funext slot; fin_cases slot <;> rfl) rfl rfl
  have feedBase := seedQueryMoveAll .feedOffset base restored after rfl rfl (by
      change Function.update (Function.update (seedQueryTapes restored) (16 : Fin 20) ([]++base.reverse++body)) 19 [] = _
      rw [List.nil_append,reversible]
      funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := seedQueryThen (seedQueryThen save feedSide) feedBase
  rw [seedQueryBatchShape]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change side.length+1+(side.reverse.length+1)+(base.length+1) ≤ base.length+2*side.length+3
  simp only [List.length_reverse]
  omega

private noncomputable def seedQueryRunBatch (h : ℕ) (input : SteinerForestSeedQueryInput) :
    let raw := seedQueryBatchInput h input
    let output := steinerUnaryForestSeedQueryAnswer h input
    SeedQueryRun (seedQueryCfg (some seedQueryBatchLabel) [(16,raw)]) (seedQueryCfg none [(16,output)])
      (steinerUnaryForestSeedPositionBatchClock.eval raw.length+1) := by
  let raw := seedQueryBatchInput h input
  let output := steinerUnaryForestSeedQueryAnswer h input
  let passive : Fin 20 → List SeedQuerySymbol := fun _ => []
  have entered := StackIndexEmbedding.mountedReturn_singleton seedQueryBatchSlots seedQueryBatchTag .finish passive
    (fun _ => rfl) rfl (initList SeedQueryBatch raw) 0 raw seedQueryBatchLabel seedQueryInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_singleton seedQueryBatchSlots seedQueryBatchTag .finish passive
    (fun _ => rfl) rfl (haltList SeedQueryBatch output) 0 output .finish seedQueryInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime SeedQueryBatch raw (some output) (steinerUnaryForestSeedPositionBatchClock.eval raw.length) :=
    steinerUnaryForestSeedPositionBatchMachine_run (steinerForestSeedBaseValue input.base) input.sideBlock
      (steinerHistoryPrefixRanks input.base.vertices h input.labels)
  have run := StackIndexEmbedding.mountedReturn_run seedQueryBatchSlots seedQueryBatchTag .finish passive
    (base := SeedQueryBatch.m) (host := seedQueryProgram) (fun _ => rfl) child
  rw [entered,left] at run
  have done : SeedQueryRun (seedQueryCfg (some .finish) [(16,output)]) (seedQueryCfg none [(16,output)]) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact seedQueryThen run done

private theorem seedQueryPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small big order
  change p.eval small ≤ p.eval big
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

private theorem seedQueryInputShape (h : ℕ) (input : SteinerForestSeedQueryInput) :
    (encodeSteinerUnaryForestSeedQuery h input).length =
      (seedQueryBaseWord input).length+(seedQueryRanksWord h input).length+(seedQuerySideWord input).length+2 := by
  simp only [encodeSteinerUnaryForestSeedQuery,List.length_append,List.length_cons]
  omega

private theorem seedQueryBaseLength (h : ℕ) (input : SteinerForestSeedQueryInput) :
    (seedQueryRootWord input).length ≤ steinerUnaryForestSeedBaseFrame.eval (encodeSteinerUnaryForestSeedQuery h input).length := by
  let X := (encodeSteinerUnaryForestSeedQuery h input).length
  have shape : X = (seedQueryBaseWord input).length+(seedQueryRanksWord h input).length+(seedQuerySideWord input).length+2 :=
    seedQueryInputShape h input
  have original := steinerUnaryForestSeedBaseAnswer_length_le input.base
  have frame : (encodeSteinerUnaryForestSeedBase input.base).length = (seedQueryBaseWord input).length := (List.length_map _).symm
  have ordered := seedQueryPolyMono steinerUnaryForestSeedBaseFrame (show (encodeSteinerUnaryForestSeedBase input.base).length ≤ X by omega)
  rw [← seedQueryBaseShape,List.length_map]
  exact original.trans ordered

/-- Both computed subroutine replies and the side field fit this final address-stage frame. -/
noncomputable def steinerUnaryForestSeedQueryInputFrame (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestSeedBaseFrame+steinerUnaryHistoryRankScanFrame h+Polynomial.X+Polynomial.C 1

private theorem seedQueryBatchLength (h : ℕ) (input : SteinerForestSeedQueryInput) :
    (seedQueryBatchInput h input).length ≤ (steinerUnaryForestSeedQueryInputFrame h).eval (encodeSteinerUnaryForestSeedQuery h input).length := by
  let X := (encodeSteinerUnaryForestSeedQuery h input).length
  have shape : X = (seedQueryBaseWord input).length+(seedQueryRanksWord h input).length+(seedQuerySideWord input).length+2 :=
    seedQueryInputShape h input
  have base : (seedQueryRootWord input).length ≤ steinerUnaryForestSeedBaseFrame.eval X := seedQueryBaseLength h input
  have rawLength : (encodeSteinerUnaryHistoryRankScan input.base.vertices h input.labels).length =
      (seedQueryRanksWord h input).length := (List.length_map _).symm
  have ranks : (seedQueryRankReply h input).length ≤ (steinerUnaryHistoryRankScanFrame h).eval X := by
    simp only [seedQueryRankReply,List.length_map]
    exact (steinerUnaryHistoryRankScanAnswer_length_le input.base.vertices h input.labels).trans (seedQueryPolyMono _ (by omega))
  change _ ≤ (steinerUnaryForestSeedQueryInputFrame h).eval X
  rw [seedQueryBatchShape]
  simp only [List.length_append,List.length_cons,steinerUnaryForestSeedQueryInputFrame,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  omega

/-- The native clock charges base and rank computation, then addressing on their actual outputs. -/
noncomputable def steinerUnaryForestSeedQueryClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestSeedBaseClock+steinerUnaryHistoryRankScanClock h+
    steinerUnaryForestSeedPositionBatchClock.comp (steinerUnaryForestSeedQueryInputFrame h)+
    Polynomial.C 2*(Polynomial.X+steinerUnaryForestSeedBaseFrame)+Polynomial.C 9

/-- All three mounted native computations execute with their intermediate unary words on live tapes. -/
noncomputable def steinerUnaryForestSeedQueryMachine_run (h : ℕ) (input : SteinerForestSeedQueryInput) :
    let raw := encodeSteinerUnaryForestSeedQuery h input
    TM2OutputsInTime steinerUnaryForestSeedQueryMachine raw (some (steinerUnaryForestSeedQueryAnswer h input))
      ((steinerUnaryForestSeedQueryClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestSeedQuery h input
  let X := raw.length
  let output := steinerUnaryForestSeedQueryAnswer h input
  let U := (seedQueryBaseWord input).length
  let R := (seedQueryRanksWord h input).length
  let S := (seedQuerySideWord input).length
  let N := (seedQueryRootWord input).length
  let single := (encodeSteinerUnaryForestSeedBase input.base).length
  let history := (encodeSteinerUnaryHistoryRankScan input.base.vertices h input.labels).length
  let batch := (seedQueryBatchInput h input).length
  have shape : X = U+R+S+2 := seedQueryInputShape h input
  have baseSize : single = U := (List.length_map _).symm
  have rankSize : history = R := (List.length_map _).symm
  have savedBase := seedQueryPrepareBase h input
  have base := seedQueryRunBase input (seedQueryRanksWord h input++seedQueryDivider::seedQuerySideWord input)
  have savedRanks := seedQueryPrepareRanks h input
  have ranks := seedQueryRunRanks h input
  have framed := seedQueryPrepareBatch h input
  have address := seedQueryRunBatch h input
  have all := seedQueryThen (seedQueryThen (seedQueryThen (seedQueryThen (seedQueryThen savedBase base) savedRanks) ranks) framed) address
  have initial : seedQueryCfg (some (.move .saveBase)) [(17,raw)] = initList steinerUnaryForestSeedQueryMachine raw := by
    apply congrArg (TM2.Cfg.mk (some (SeedQueryLabel.move .saveBase)) seedQueryInitial)
    funext slot; fin_cases slot <;> rfl
  have final : seedQueryCfg none [(16,output)] = haltList steinerUnaryForestSeedQueryMachine output := by
    apply congrArg (TM2.Cfg.mk none seedQueryInitial)
    funext slot; fin_cases slot <;> rfl
  change SeedQueryRun (seedQueryCfg (some (.move .saveBase)) [(17,raw)]) (seedQueryCfg none [(16,output)]) _ at all
  rw [initial,final] at all
  have baseFits : N ≤ steinerUnaryForestSeedBaseFrame.eval X := seedQueryBaseLength h input
  have firstTime : steinerUnaryForestSeedBaseClock.eval single ≤ steinerUnaryForestSeedBaseClock.eval X := seedQueryPolyMono _ (by omega)
  have rankTime : (steinerUnaryHistoryRankScanClock h).eval history ≤ (steinerUnaryHistoryRankScanClock h).eval X := seedQueryPolyMono _ (by omega)
  have batchTime : steinerUnaryForestSeedPositionBatchClock.eval batch ≤
      steinerUnaryForestSeedPositionBatchClock.eval ((steinerUnaryForestSeedQueryInputFrame h).eval X) :=
    seedQueryPolyMono _ (seedQueryBatchLength h input)
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change U*2+2+steinerUnaryForestSeedBaseClock.eval single+(N+2*R+3)+(steinerUnaryHistoryRankScanClock h).eval history+
    (N+2*S+3)+(steinerUnaryForestSeedPositionBatchClock.eval batch+1) ≤ (steinerUnaryForestSeedQueryClock h).eval X
  simp only [steinerUnaryForestSeedQueryClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  omega

/-- Fixing the height gives a polynomial-time address calculation from the prepared unary dimensions. -/
noncomputable def steinerUnaryForestSeedQueryMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime (encodeSteinerUnaryForestSeedQuery h) id (steinerUnaryForestSeedQueryAnswer h) where
  tm := steinerUnaryForestSeedQueryMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestSeedQueryClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestSeedQueryMachine_run h input

/-- The framed address prefix has polynomial length for the subsequent native lookup. -/
noncomputable def steinerUnaryForestSeedQueryFrame (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestSeedPositionBatchFrame.comp (steinerUnaryForestSeedQueryInputFrame h)

theorem steinerUnaryForestSeedQueryAnswer_length_le (h : ℕ) (input : SteinerForestSeedQueryInput) :
    (steinerUnaryForestSeedQueryAnswer h input).length ≤
      (steinerUnaryForestSeedQueryFrame h).eval (encodeSteinerUnaryForestSeedQuery h input).length := by
  have output := steinerUnaryForestSeedPositionBatchAnswer_length_le (steinerForestSeedBaseValue input.base)
    input.sideBlock (steinerHistoryPrefixRanks input.base.vertices h input.labels)
  simp only [steinerUnaryForestSeedQueryFrame,Polynomial.eval_comp]
  exact output.trans (seedQueryPolyMono _ (seedQueryBatchLength h input))

end OnlineReachabilityPreservers
