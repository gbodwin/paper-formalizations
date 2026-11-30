import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerForestSeedPositionBatch
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryForestSeedBaseMachine

/-! Form every gate and ancestor seed request from the unary block base and prefix ranks. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PositionBatchSymbol := SteinerSeedLowCellLookupSymbol
private def positionBatchBoundary : PositionBatchSymbol := Sum.inl ()
private def positionBatchRawDivider : PositionBatchSymbol := Sum.inr steinerGraphSeedEarlyDivider
private def positionBatchField : PositionBatchSymbol := Sum.inr (steinerGraphSeedWordSymbol none)
private def positionBatchTally : PositionBatchSymbol := Sum.inr (steinerGraphSeedWordSymbol (some true))
private def positionBatchTallies (count : ℕ) : List PositionBatchSymbol := List.replicate count positionBatchTally

/-- The output starts with the gate. A nonroot offset adds the side's block and its own rank. -/
def steinerForestSeedPositionBatch (base sideBlock : ℕ) (ranks : List ℕ) : List ℕ :=
  base::ranks.map (fun rank => base+sideBlock+1+rank)

/-- The arithmetic requests from the native history ranks are the exact canonical decoder requests. -/
theorem steinerForestSeedPositionBatch_original {n : ℕ} (h : ℕ) (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    let input : SteinerForestSeedBaseInput := ⟨n,heightLexBlockCount n h,(forestScale G h).log2+1,trial.val,root.val,tier.val⟩
    let block := heightLexBlockCount n h*(if side then 1 else 0)
    steinerForestSeedPositionBatch (steinerForestSeedBaseValue input) block
      (steinerHistoryPrefixRanks n h (node.val.map Fin.val)) = steinerForestTierSeedPositions h G trial root tier side node := by
  rw [steinerForestTierSeedPositions_ranks]
  dsimp only [steinerForestSeedPositionBatch,steinerForestSeedBaseValue,steinerForestTierSeedBase]
  congr 1
  apply List.map_congr_left
  intro rank _
  simp only [steinerForestAncestorSeedAddress]
  omega

/-- Tag the history scan's return symbols for the address program. -/
def steinerForestSeedPositionRankWire : (Unit ⊕ Option Bool) → SteinerSeedLowCellLookupSymbol
  | .inl _ => positionBatchRawDivider
  | .inr word => Sum.inr (steinerGraphSeedWordSymbol word)

/-- The base and side fields precede the tagged history rank records. -/
def encodeSteinerUnaryForestSeedPositionBatch (base sideBlock : ℕ) (ranks : List ℕ) : List SteinerSeedLowCellLookupSymbol :=
  positionBatchTallies base++positionBatchRawDivider::(positionBatchTallies sideBlock++positionBatchRawDivider::
    (encodeSteinerUnaryHistoryRankWords ranks).map steinerForestSeedPositionRankWire)

/-- The output is the address prefix of the native seed lookup input. -/
def steinerUnaryForestSeedPositionBatchAnswer (base sideBlock : ℕ) (ranks : List ℕ) : List SteinerSeedLowCellLookupSymbol :=
  encodeSteinerSeedLowCellLookupAddresses (steinerForestSeedPositionBatch base sideBlock ranks)

private def positionBatchRanks (ranks : List ℕ) : List PositionBatchSymbol :=
  (encodeSteinerUnaryHistoryRankWords ranks).map steinerForestSeedPositionRankWire

private theorem positionBatchRanks_cons (rank : ℕ) (ranks : List ℕ) :
    positionBatchRanks (rank::ranks) = positionBatchTallies rank++positionBatchRawDivider::positionBatchRanks ranks := by
  simp only [positionBatchRanks,encodeSteinerUnaryHistoryRankWords,List.flatMap_cons,List.map_append,List.map_cons,
    List.map_replicate,List.append_assoc,List.cons_append,List.nil_append,positionBatchTallies]
  rfl

private def positionBatchRow (slot : ℕ) : List PositionBatchSymbol :=
  positionBatchField::(positionBatchTallies slot++[positionBatchField,positionBatchBoundary,positionBatchBoundary])

private theorem positionBatchAddresses_cons (slot : ℕ) (rest : List ℕ) :
    encodeSteinerSeedLowCellLookupAddresses (slot::rest) = positionBatchRow slot++encodeSteinerSeedLowCellLookupAddresses rest := by
  let tag : (Unit ⊕ Option Bool) → PositionBatchSymbol := fun
    | .inl mark => .inl mark
    | .inr word => .inr (steinerGraphSeedWordSymbol word)
  simp only [encodeSteinerSeedLowCellLookupAddresses,steinerSeedLowCellLookupRequests,encodeSteinerUnaryRankedHistoryDraws,
    List.map_cons,List.flatMap_cons,List.map_append]
  change ((((none::(List.replicate slot (some true)++[none])).map (Sum.inr : Option Bool → Unit ⊕ Option Bool)).map tag)++
    [positionBatchBoundary,positionBatchBoundary])++encodeSteinerSeedLowCellLookupAddresses rest = _
  simp only [List.map_append,List.map_cons,List.map_replicate,List.cons_append,List.append_assoc,List.map_nil,
    List.nil_append,positionBatchRow,positionBatchTallies]
  rfl

private inductive PositionBatchMove where
  | base | side | rank | reverse
  deriving DecidableEq

private instance : Fintype PositionBatchMove where
  elems := {.base,.side,.rank,.reverse}
  complete move := by cases move <;> decide

private inductive PositionBatchLabel where
  | move (phase : PositionBatchMove) | copy (restart : Bool) | restore (restart : Bool)
  | start | endRoot | peek | erase
  deriving Fintype

private abbrev PositionBatchRegister := Option PositionBatchSymbol
private abbrev PositionBatchCode := StackMachineTag.Program (Fin 4) PositionBatchSymbol PositionBatchLabel PositionBatchRegister

private def positionBatchNext (label : PositionBatchLabel) : PositionBatchCode := load (fun _ => none) (goto fun _ => label)

private def positionBatchTransfer (source destination : Fin 4) (apart : source ≠ destination)
    (delimiter : Option PositionBatchSymbol) (inserted : List PositionBatchSymbol) (phase : PositionBatchMove)
    (after : Option PositionBatchLabel) : StackPrefixMove (Fin 4) PositionBatchSymbol PositionBatchLabel PositionBatchRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := inserted
  again := .move phase
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def positionBatchTrailer : List PositionBatchSymbol := [positionBatchBoundary,positionBatchBoundary,positionBatchField]

private def positionBatchTransferPart : PositionBatchMove →
    StackPrefixMove (Fin 4) PositionBatchSymbol PositionBatchLabel PositionBatchRegister
  | .base => positionBatchTransfer 0 1 (by decide) (some positionBatchRawDivider) [] .base (some .start)
  | .side => positionBatchTransfer 0 1 (by decide) (some positionBatchRawDivider) [positionBatchTally] .side (some .peek)
  | .rank => positionBatchTransfer 0 2 (by decide) (some positionBatchRawDivider) positionBatchTrailer .rank (some .peek)
  | .reverse => positionBatchTransfer 2 0 (by decide) none [] .reverse none

private def positionBatchCopy (nonroot : Bool) : StackWordCopy (Fin 4) PositionBatchSymbol PositionBatchLabel PositionBatchRegister where
  source := 1
  scratch := 3
  destination := 2
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy nonroot
  restore := .restore nonroot
  after := some (if nonroot then .move .rank else .endRoot)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def positionBatchStart (nonroot : Bool) : PositionBatchCode :=
  push 2 (fun _ => positionBatchField) (positionBatchNext (.copy nonroot))

private def positionBatchProgram : PositionBatchLabel → PositionBatchCode
  | .move phase => (positionBatchTransferPart phase).code
  | .copy nonroot => (positionBatchCopy nonroot).scanCode
  | .restore nonroot => (positionBatchCopy nonroot).restorePart.code
  | .start => positionBatchStart false
  | .endRoot => push 2 (fun _ => positionBatchField) <| push 2 (fun _ => positionBatchBoundary) <|
      push 2 (fun _ => positionBatchBoundary) (positionBatchNext (.move .side))
  | .peek => pop 0 (fun _ => id) <| branch Option.isSome
      (push 0 (fun r => r.getD positionBatchRawDivider) (positionBatchStart true)) (positionBatchNext .erase)
  | .erase => pop 1 (fun _ => id) <| branch Option.isSome
      (positionBatchNext .erase) (positionBatchNext (.move .reverse))

/-- Compute the ordered unary address frame by reusing the same offset for every history rank. -/
abbrev steinerUnaryForestSeedPositionBatchMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 0
  Γ _ := PositionBatchSymbol
  Λ := PositionBatchLabel
  σ := PositionBatchRegister
  m := positionBatchProgram
  main := .move .base
  initialState := none

private def positionBatchTapes (live offset output : List PositionBatchSymbol) : Fin 4 → List PositionBatchSymbol :=
  ![live,offset,output,[]]

private def positionBatchCfg (label : Option PositionBatchLabel) (live offset output : List PositionBatchSymbol) :
    steinerUnaryForestSeedPositionBatchMachine.Cfg := ⟨label,none,positionBatchTapes live offset output⟩

private abbrev PositionBatchRun (a b : steinerUnaryForestSeedPositionBatchMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestSeedPositionBatchMachine.step a (some b) time

private def positionBatchThen {a b c : steinerUnaryForestSeedPositionBatchMachine.Cfg} {x y : ℕ}
    (first : PositionBatchRun a b x) (last : PositionBatchRun b c y) : PositionBatchRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private theorem positionBatchTallies_clean (count : ℕ) : positionBatchRawDivider ∉ positionBatchTallies count := by
  intro member
  have same := List.eq_of_mem_replicate member
  cases same

private def positionBatchSplit (phase : PositionBatchMove) (count : ℕ) (tail : List PositionBatchSymbol)
    (before after : Fin 4 → List PositionBatchSymbol)
    (input : before (positionBatchTransferPart phase).source = positionBatchTallies count++positionBatchRawDivider::tail)
    (marker : (positionBatchTransferPart phase).delimiter = some positionBatchRawDivider)
    (ends : (positionBatchTransferPart phase).afterTapes (positionBatchTallies count) (positionBatchRawDivider::tail) before = after)
    (initialized : (positionBatchTransferPart phase).initial = none) (label : (positionBatchTransferPart phase).again = .move phase) :
    EvalsToInTime steinerUnaryForestSeedPositionBatchMachine.step ⟨some (.move phase),none,before⟩
      (some ⟨(positionBatchTransferPart phase).after,none,after⟩) (count+1) := by
  let part := positionBatchTransferPart phase
  have allowed (letter : PositionBatchSymbol) (member : letter ∈ positionBatchTallies count) : part.accept (some letter) = true := by
    have distinct : letter ≠ positionBatchRawDivider := fun same => positionBatchTallies_clean count (same ▸ member)
    simp [part,StackPrefixMove.accept,marker,distinct]
  have stop : part.accept (positionBatchRawDivider::tail).head? = false := by simp [part,StackPrefixMove.accept,marker]
  have on : positionBatchProgram part.again = part.code := by rw [show part.again = .move phase from label]; rfl
  have run := part.run (host := positionBatchProgram) on (positionBatchTallies count) (positionBatchRawDivider::tail) before input allowed stop
  rw [show part.afterTapes _ _ _ = _ from ends,show part.initial = _ from initialized,show part.again = _ from label] at run
  rw [show (positionBatchTallies count).length = count by simp [positionBatchTallies]] at run
  exact run

private theorem positionBatchReverseTallies (count : ℕ) : (positionBatchTallies count).reverse = positionBatchTallies count := by
  simp only [positionBatchTallies,List.reverse_replicate]

private theorem positionBatchAdd (left right : ℕ) : positionBatchTallies left++positionBatchTallies right = positionBatchTallies (left+right) := by
  simp only [positionBatchTallies,List.replicate_add]

private theorem positionBatchRow_reverse (slot : ℕ) : (positionBatchRow slot).reverse =
    positionBatchTrailer++positionBatchTallies slot++[positionBatchField] := by
  simp only [positionBatchRow,List.reverse_cons,List.reverse_append,positionBatchReverseTallies,
    positionBatchTrailer,List.reverse_nil,List.nil_append,List.singleton_append,List.append_assoc]
  rfl

private theorem positionBatchUpdate0 (live offset output word : List PositionBatchSymbol) :
    Function.update (positionBatchTapes live offset output) 0 word = positionBatchTapes word offset output := by
  funext slot; fin_cases slot <;> rfl

private theorem positionBatchUpdate1 (live offset output word : List PositionBatchSymbol) :
    Function.update (positionBatchTapes live offset output) 1 word = positionBatchTapes live word output := by
  funext slot; fin_cases slot <;> rfl

private theorem positionBatchUpdate2 (live offset output word : List PositionBatchSymbol) :
    Function.update (positionBatchTapes live offset output) 2 word = positionBatchTapes live offset word := by
  funext slot; fin_cases slot <;> rfl

private def positionBatchLoadBase (base : ℕ) (tail : List PositionBatchSymbol) :
    PositionBatchRun (positionBatchCfg (some (.move .base)) (positionBatchTallies base++positionBatchRawDivider::tail) [] [])
      (positionBatchCfg (some .start) tail (positionBatchTallies base) []) (base+1) := by
  let before := positionBatchTapes (positionBatchTallies base++positionBatchRawDivider::tail) [] []
  let after := positionBatchTapes tail (positionBatchTallies base) []
  exact positionBatchSplit .base base tail before after rfl rfl (by
    change Function.update (Function.update before (1 : Fin 4) ([]++(positionBatchTallies base).reverse++[])) 0 tail = _
    rw [List.nil_append,List.append_nil,positionBatchReverseTallies]
    funext slot; fin_cases slot <;> rfl) rfl rfl

private def positionBatchCopyOffset (nonroot : Bool) (offset : ℕ) (live output : List PositionBatchSymbol) :
    PositionBatchRun (positionBatchCfg (some (.copy nonroot)) live (positionBatchTallies offset) output)
      (positionBatchCfg (some (if nonroot then .move .rank else .endRoot)) live (positionBatchTallies offset)
        (positionBatchTallies offset++output)) (2*offset+2) := by
  let before := positionBatchTapes live (positionBatchTallies offset) output
  have run := (positionBatchCopy nonroot).run (host := positionBatchProgram) rfl rfl (positionBatchTallies offset) before rfl rfl
  change EvalsToInTime steinerUnaryForestSeedPositionBatchMachine.step ⟨some (.copy nonroot),none,before⟩
    (some ⟨some (if nonroot then .move .rank else .endRoot),none,
      Function.update before 2 ((positionBatchTallies offset).reverse++output)⟩) _ at run
  rw [positionBatchReverseTallies] at run
  have ends : Function.update before 2 (positionBatchTallies offset++output) =
      positionBatchTapes live (positionBatchTallies offset) (positionBatchTallies offset++output) := by
    funext slot; fin_cases slot <;> rfl
  rw [ends] at run
  rw [show (positionBatchTallies offset).length = offset by simp [positionBatchTallies]] at run
  exact run

private def positionBatchRoot (base : ℕ) (tail : List PositionBatchSymbol) :
    PositionBatchRun (positionBatchCfg (some .start) tail (positionBatchTallies base) [])
      (positionBatchCfg (some (.move .side)) tail (positionBatchTallies base) (positionBatchRow base).reverse) (2*base+4) := by
  let tallies := positionBatchTallies base
  have start : PositionBatchRun (positionBatchCfg (some .start) tail tallies [])
      (positionBatchCfg (some (.copy false)) tail tallies [positionBatchField]) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (TM2.stepAux (positionBatchProgram .start) none (positionBatchTapes tail tallies [])) =
      some ⟨some (.copy false),none,positionBatchTapes tail tallies [positionBatchField]⟩
    simp only [positionBatchProgram,positionBatchStart,TM2.stepAux,positionBatchNext,positionBatchUpdate2]
    rfl
  have copy := positionBatchCopyOffset false base tail [positionBatchField]
  have finish : PositionBatchRun (positionBatchCfg (some .endRoot) tail tallies (tallies++[positionBatchField]))
      (positionBatchCfg (some (.move .side)) tail tallies (positionBatchRow base).reverse) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (TM2.stepAux (positionBatchProgram .endRoot) none (positionBatchTapes tail tallies (tallies++[positionBatchField]))) =
      some ⟨some (.move .side),none,positionBatchTapes tail tallies (positionBatchRow base).reverse⟩
    simp only [positionBatchProgram,TM2.stepAux,positionBatchNext,positionBatchUpdate2,positionBatchRow_reverse]
    rfl
  have run := positionBatchThen (positionBatchThen start copy) finish
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def positionBatchLoadSide (base sideBlock : ℕ) (tail output : List PositionBatchSymbol) :
    PositionBatchRun (positionBatchCfg (some (.move .side)) (positionBatchTallies sideBlock++positionBatchRawDivider::tail)
      (positionBatchTallies base) output)
      (positionBatchCfg (some .peek) tail (positionBatchTallies (base+sideBlock+1)) output) (sideBlock+1) := by
  let before := positionBatchTapes (positionBatchTallies sideBlock++positionBatchRawDivider::tail) (positionBatchTallies base) output
  let after := positionBatchTapes tail (positionBatchTallies (base+sideBlock+1)) output
  exact positionBatchSplit .side sideBlock tail before after rfl rfl (by
    change Function.update (Function.update before (1 : Fin 4)
      ([positionBatchTally]++(positionBatchTallies sideBlock).reverse++positionBatchTallies base)) 0 tail = _
    rw [show ([positionBatchTally] : List PositionBatchSymbol) = positionBatchTallies 1 from rfl,
      positionBatchReverseTallies,positionBatchAdd,positionBatchAdd,
      show 1+sideBlock+base = base+sideBlock+1 by omega]
    funext slot; fin_cases slot <;> rfl) rfl rfl

private def positionBatchPeekRank (live offset output : List PositionBatchSymbol) (present : live ≠ []) :
    PositionBatchRun (positionBatchCfg (some .peek) live offset output)
      (positionBatchCfg (some (.copy true)) live offset (positionBatchField::output)) 1 := by
  cases live with
  | nil => exact False.elim (present rfl)
  | cons letter rest =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have live : positionBatchTapes (letter::rest) offset output 0 = letter::rest := rfl
    change some (TM2.stepAux (positionBatchProgram .peek) none (positionBatchTapes (letter::rest) offset output)) =
      some ⟨some (.copy true),none,positionBatchTapes (letter::rest) offset (positionBatchField::output)⟩
    simp only [positionBatchProgram,TM2.stepAux,live,List.head?_cons,List.tail_cons,id_eq,Option.isSome_some,Bool.cond_true,
      Option.getD_some,positionBatchUpdate0,positionBatchUpdate2,positionBatchStart,positionBatchNext]
    rfl

private def positionBatchEndRank (offset rank : ℕ) (tail output : List PositionBatchSymbol) :
    PositionBatchRun (positionBatchCfg (some (.move .rank)) (positionBatchTallies rank++positionBatchRawDivider::tail)
      (positionBatchTallies offset) (positionBatchTallies offset++positionBatchField::output))
      (positionBatchCfg (some .peek) tail (positionBatchTallies offset) ((positionBatchRow (offset+rank)).reverse++output)) (rank+1) := by
  let before := positionBatchTapes (positionBatchTallies rank++positionBatchRawDivider::tail)
    (positionBatchTallies offset) (positionBatchTallies offset++positionBatchField::output)
  let after := positionBatchTapes tail (positionBatchTallies offset) ((positionBatchRow (offset+rank)).reverse++output)
  exact positionBatchSplit .rank rank tail before after rfl rfl (by
    change Function.update (Function.update before (2 : Fin 4) (positionBatchTrailer++(positionBatchTallies rank).reverse++
      (positionBatchTallies offset++positionBatchField::output))) 0 tail = _
    rw [positionBatchUpdate2,positionBatchUpdate0]
    have row : positionBatchTrailer++(positionBatchTallies rank).reverse++(positionBatchTallies offset++positionBatchField::output) =
        (positionBatchRow (offset+rank)).reverse++output := by
      simp only [positionBatchRow_reverse,positionBatchReverseTallies,List.append_assoc,List.singleton_append]
      rw [← List.append_assoc (positionBatchTallies rank),positionBatchAdd,Nat.add_comm rank offset]
    rw [row]) rfl rfl

private def positionBatchOneRow (offset rank : ℕ) (tail output : List PositionBatchSymbol) :
    PositionBatchRun (positionBatchCfg (some .peek) (positionBatchTallies rank++positionBatchRawDivider::tail)
      (positionBatchTallies offset) output)
      (positionBatchCfg (some .peek) tail (positionBatchTallies offset) ((positionBatchRow (offset+rank)).reverse++output))
      (2*offset+rank+4) := by
  let live := positionBatchTallies rank++positionBatchRawDivider::tail
  have existsRank : live ≠ [] := by simp [live]
  have beginRow := positionBatchPeekRank live (positionBatchTallies offset) output existsRank
  have copy := positionBatchCopyOffset true offset live (positionBatchField::output)
  have finish := positionBatchEndRank offset rank tail output
  have run := positionBatchThen (positionBatchThen beginRow copy) finish
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def positionBatchPeekDone (offset output : List PositionBatchSymbol) :
    PositionBatchRun (positionBatchCfg (some .peek) [] offset output) (positionBatchCfg (some .erase) [] offset output) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have empty : positionBatchTapes [] offset output 0 = [] := rfl
  change some (TM2.stepAux (positionBatchProgram .peek) none (positionBatchTapes [] offset output)) =
    some ⟨some .erase,none,positionBatchTapes [] offset output⟩
  simp only [positionBatchProgram,TM2.stepAux,empty,List.head?_nil,List.tail_nil,id_eq,Option.isSome_none,Bool.cond_false,
    positionBatchNext,positionBatchUpdate0]

private def positionBatchLoop (offset limit : ℕ) (ranks : List ℕ) (output : List PositionBatchSymbol)
    (offsetFits : offset ≤ limit) (rankFits : ∀ rank ∈ ranks, rank ≤ limit) :
    PositionBatchRun (positionBatchCfg (some .peek) (positionBatchRanks ranks) (positionBatchTallies offset) output)
      (positionBatchCfg (some .erase) [] (positionBatchTallies offset)
        ((encodeSteinerSeedLowCellLookupAddresses (ranks.map (offset+·))).reverse++output))
      (ranks.length*(3*limit+4)+1) := by
  induction ranks generalizing output with
  | nil =>
    simpa only [positionBatchRanks,encodeSteinerUnaryHistoryRankWords,encodeSteinerSeedLowCellLookupAddresses,
      steinerSeedLowCellLookupRequests,encodeSteinerUnaryRankedHistoryDraws,List.map_nil,List.flatMap_nil,
      List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_mul,Nat.zero_add] using positionBatchPeekDone (positionBatchTallies offset) output
  | cons rank rest ih =>
    have first := positionBatchOneRow offset rank (positionBatchRanks rest) output
    have last := ih ((positionBatchRow (offset+rank)).reverse++output) (fun u member => rankFits u (List.mem_cons_of_mem _ member))
    have all := positionBatchThen first last
    simp only [positionBatchRanks_cons,List.map_cons,positionBatchAddresses_cons,List.reverse_append,List.append_assoc,List.length_cons]
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    have rankLe := rankFits rank List.mem_cons_self
    simp only [Nat.add_mul,Nat.one_mul]
    omega

private def positionBatchErase (offset output : List PositionBatchSymbol) :
    PositionBatchRun (positionBatchCfg (some .erase) [] offset output) (positionBatchCfg (some (.move .reverse)) [] [] output)
      (offset.length+1) := by
  induction offset with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have empty : positionBatchTapes [] [] output 1 = [] := rfl
    change some (TM2.stepAux (positionBatchProgram .erase) none (positionBatchTapes [] [] output)) =
      some ⟨some (.move .reverse),none,positionBatchTapes [] [] output⟩
    simp only [positionBatchProgram,TM2.stepAux,empty,List.head?_nil,List.tail_nil,id_eq,Option.isSome_none,Bool.cond_false,
      positionBatchNext,positionBatchUpdate1]
  | cons letter rest ih =>
    have move : PositionBatchRun (positionBatchCfg (some .erase) [] (letter::rest) output)
        (positionBatchCfg (some .erase) [] rest output) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      have live : positionBatchTapes [] (letter::rest) output 1 = letter::rest := rfl
      change some (TM2.stepAux (positionBatchProgram .erase) none (positionBatchTapes [] (letter::rest) output)) =
        some ⟨some .erase,none,positionBatchTapes [] rest output⟩
      simp only [positionBatchProgram,TM2.stepAux,live,List.head?_cons,List.tail_cons,id_eq,Option.isSome_some,Bool.cond_true,
        positionBatchNext,positionBatchUpdate1]
    simpa only [List.length_cons,Nat.add_comm 1] using positionBatchThen move ih

private def positionBatchFinish (word : List PositionBatchSymbol) :
    PositionBatchRun (positionBatchCfg (some (.move .reverse)) [] [] word.reverse) (positionBatchCfg none word [] [])
      (word.length+1) := by
  let before := positionBatchTapes [] [] word.reverse
  let part := positionBatchTransferPart .reverse
  have run := part.runAll (host := positionBatchProgram) rfl word.reverse before rfl rfl
  have after : part.afterTapes word.reverse [] before = positionBatchTapes word [] [] := by
    change Function.update (Function.update before (0 : Fin 4) ([]++word.reverse.reverse++[])) 2 [] = _
    rw [List.nil_append,List.reverse_reverse,List.append_nil,positionBatchUpdate0,positionBatchUpdate2]
  rw [after,List.length_reverse] at run
  exact run

private theorem positionBatchRanks_length_cons (rank : ℕ) (rest : List ℕ) :
    (positionBatchRanks (rank::rest)).length = rank+1+(positionBatchRanks rest).length := by
  rw [positionBatchRanks_cons]
  simp only [List.length_append,List.length_cons,positionBatchTallies,List.length_replicate]
  omega

private theorem positionBatchRanks_count (ranks : List ℕ) : ranks.length ≤ (positionBatchRanks ranks).length := by
  induction ranks with
  | nil => exact Nat.zero_le _
  | cons rank rest ih => rw [List.length_cons,positionBatchRanks_length_cons]; omega

private theorem positionBatchRanks_one_le (ranks : List ℕ) (rank : ℕ) (member : rank ∈ ranks) :
    rank ≤ (positionBatchRanks ranks).length := by
  induction ranks with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons first rest ih =>
    rw [positionBatchRanks_length_cons]
    rcases List.mem_cons.mp member with rfl | suffix
    · omega
    · have bound := ih suffix
      omega

private theorem positionBatchAddrLength (slots : List ℕ) (limit : ℕ) (fit : ∀ slot ∈ slots, slot ≤ limit) :
    (encodeSteinerSeedLowCellLookupAddresses slots).length ≤ slots.length*(limit+4) := by
  induction slots with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact le_rfl
  | cons slot rest ih =>
    have first := fit slot List.mem_cons_self
    have last := ih (fun v inside => fit v (List.mem_cons_of_mem slot inside))
    rw [positionBatchAddresses_cons]
    simp only [List.length_append,positionBatchRow,positionBatchTallies,List.length_cons,List.length_nil,List.length_replicate,
      Nat.add_mul,Nat.one_mul]
    omega

private theorem positionBatchInputLength (base sideBlock : ℕ) (ranks : List ℕ) :
    (encodeSteinerUnaryForestSeedPositionBatch base sideBlock ranks).length = base+sideBlock+(positionBatchRanks ranks).length+2 := by
  change (positionBatchTallies base++positionBatchRawDivider::(positionBatchTallies sideBlock++positionBatchRawDivider::
    positionBatchRanks ranks)).length = _
  simp only [List.length_append,List.length_cons,positionBatchTallies,List.length_replicate]
  omega

/-- The output contains one root row and one row per supplied prefix. -/
noncomputable def steinerUnaryForestSeedPositionBatchFrame : Polynomial ℕ :=
  (Polynomial.X+Polynomial.C 1)*(Polynomial.C 2*Polynomial.X+Polynomial.C 4)

theorem steinerUnaryForestSeedPositionBatchAnswer_length_le (base sideBlock : ℕ) (ranks : List ℕ) :
    (steinerUnaryForestSeedPositionBatchAnswer base sideBlock ranks).length ≤
      steinerUnaryForestSeedPositionBatchFrame.eval (encodeSteinerUnaryForestSeedPositionBatch base sideBlock ranks).length := by
  let X := (encodeSteinerUnaryForestSeedPositionBatch base sideBlock ranks).length
  have shape : X = base+sideBlock+(positionBatchRanks ranks).length+2 := positionBatchInputLength base sideBlock ranks
  let slots := steinerForestSeedPositionBatch base sideBlock ranks
  have count : slots.length ≤ X+1 := by
    have rows := positionBatchRanks_count ranks
    simp only [slots,steinerForestSeedPositionBatch,List.length_cons,List.length_map]
    omega
  have fit (slot : ℕ) (present : slot ∈ slots) : slot ≤ 2*X := by
    unfold slots steinerForestSeedPositionBatch at present
    rcases List.mem_cons.mp present with rfl | later
    · omega
    · obtain ⟨rank,inside,rfl⟩ := List.mem_map.mp later
      have one := positionBatchRanks_one_le ranks rank inside
      omega
  have rows := positionBatchAddrLength slots (2*X) fit
  change (encodeSteinerSeedLowCellLookupAddresses slots).length ≤ steinerUnaryForestSeedPositionBatchFrame.eval X
  simp only [steinerUnaryForestSeedPositionBatchFrame,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  exact rows.trans (Nat.mul_le_mul_right _ count)

/-- The address batch is quadratic in the supplied unary fields and rank records. -/
noncomputable def steinerUnaryForestSeedPositionBatchClock : Polynomial ℕ :=
  Polynomial.X*(Polynomial.C 3*Polynomial.X+Polynomial.C 4)+steinerUnaryForestSeedPositionBatchFrame+
    Polynomial.C 5*Polynomial.X+Polynomial.C 9

/-- Return exactly the live lookup address frame on the main tape with no occupied scratch tape. -/
noncomputable def steinerUnaryForestSeedPositionBatchMachine_run (base sideBlock : ℕ) (ranks : List ℕ) :
    let raw := encodeSteinerUnaryForestSeedPositionBatch base sideBlock ranks
    TM2OutputsInTime steinerUnaryForestSeedPositionBatchMachine raw
      (some (steinerUnaryForestSeedPositionBatchAnswer base sideBlock ranks))
      (steinerUnaryForestSeedPositionBatchClock.eval raw.length) := by
  let raw := encodeSteinerUnaryForestSeedPositionBatch base sideBlock ranks
  let answer := steinerUnaryForestSeedPositionBatchAnswer base sideBlock ranks
  let X := raw.length
  let offset := base+sideBlock+1
  let tail := positionBatchTallies sideBlock++positionBatchRawDivider::positionBatchRanks ranks
  let root := (positionBatchRow base).reverse
  have shape : X = base+sideBlock+(positionBatchRanks ranks).length+2 := positionBatchInputLength base sideBlock ranks
  have enough : offset ≤ X := by dsimp [offset]; omega
  have rankFits (rank : ℕ) (member : rank ∈ ranks) : rank ≤ X := (positionBatchRanks_one_le ranks rank member).trans (by omega)
  have loaded := positionBatchLoadBase base tail
  have gate := positionBatchRoot base tail
  have side := positionBatchLoadSide base sideBlock (positionBatchRanks ranks) root
  have scan := positionBatchLoop offset X ranks root enough rankFits
  have reverse : answer.reverse = (encodeSteinerSeedLowCellLookupAddresses (ranks.map (offset+·))).reverse++root := by
    simp only [answer,steinerUnaryForestSeedPositionBatchAnswer,steinerForestSeedPositionBatch,positionBatchAddresses_cons,List.reverse_append]
    rfl
  rw [← reverse] at scan
  have clear := positionBatchErase (positionBatchTallies offset) answer.reverse
  have finish := positionBatchFinish answer
  have run := positionBatchThen (positionBatchThen (positionBatchThen (positionBatchThen (positionBatchThen loaded gate) side) scan) clear) finish
  have entered : positionBatchCfg (some (.move .base)) raw [] [] = initList steinerUnaryForestSeedPositionBatchMachine raw := by
    apply congrArg (TM2.Cfg.mk (some (PositionBatchLabel.move .base)) none)
    funext slot; fin_cases slot <;> rfl
  have returned : positionBatchCfg none answer [] [] = haltList steinerUnaryForestSeedPositionBatchMachine answer := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot; fin_cases slot <;> rfl
  change PositionBatchRun (positionBatchCfg (some (.move .base)) raw [] []) (positionBatchCfg none answer [] []) _ at run
  rw [entered,returned] at run
  have count : ranks.length ≤ X := (positionBatchRanks_count ranks).trans (by omega)
  have scans := Nat.mul_le_mul_right (3*X+4) count
  have output : answer.length ≤ steinerUnaryForestSeedPositionBatchFrame.eval X :=
    steinerUnaryForestSeedPositionBatchAnswer_length_le base sideBlock ranks
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (base+1)+(2*base+4)+(sideBlock+1)+(ranks.length*(3*X+4)+1)+((positionBatchTallies offset).length+1)+(answer.length+1) ≤
    steinerUnaryForestSeedPositionBatchClock.eval X
  simp only [steinerUnaryForestSeedPositionBatchClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    positionBatchTallies,List.length_replicate]
  omega

noncomputable def steinerUnaryForestSeedPositionBatchMachine_polytime :
    TM2ComputableInPolyTime (fun input : ℕ × ℕ × List ℕ => encodeSteinerUnaryForestSeedPositionBatch input.1 input.2.1 input.2.2)
      id (fun input => steinerUnaryForestSeedPositionBatchAnswer input.1 input.2.1 input.2.2) where
  tm := steinerUnaryForestSeedPositionBatchMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestSeedPositionBatchClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestSeedPositionBatchMachine_run input.1 input.2.1 input.2.2

end OnlineReachabilityPreservers
