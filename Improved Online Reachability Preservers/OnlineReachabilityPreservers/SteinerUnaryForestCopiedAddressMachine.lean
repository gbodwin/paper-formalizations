import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestCopiedRankPairsMachine
import OnlineReachabilityPreservers.SteinerUnaryForestCopyRankOffsetMachine

/-! Compute the copied capacity addresses from unary graph dimensions and history labels. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The supplied history and vertex counts accompany the root, direction, and ordered relative labels. -/
structure SteinerForestCopiedAddressInput where
  histories : ℕ
  vertices : ℕ
  root : ℕ
  side : Bool
  labels : List ℕ
  deriving DecidableEq

abbrev SteinerForestCopiedAddressSymbol := Unit ⊕ (Unit ⊕ Option Bool)
private abbrev CopiedAddressSymbol := SteinerForestCopiedAddressSymbol

private def copiedAddressBoundary : CopiedAddressSymbol := Sum.inl ()
private def copiedAddressRankBoundary : CopiedAddressSymbol := Sum.inr (Sum.inl ())
private def copiedAddressBit (b : Bool) : CopiedAddressSymbol := Sum.inr (Sum.inr (some b))

private def copiedAddressOffsetInput (input : SteinerForestCopiedAddressInput) : List Bool :=
  encodeSteinerUnaryForestCopyRankOffset input.histories input.root input.side

private def copiedAddressRankInput (h : ℕ) (input : SteinerForestCopiedAddressInput) : List (Unit ⊕ Option Bool) :=
  encodeSteinerUnaryHistoryRankScan input.vertices h input.labels

/-- The two unary operand frames are followed by the direction bit for the final copied address scan. -/
def encodeSteinerUnaryForestCopiedAddress (h : ℕ) (input : SteinerForestCopiedAddressInput) :
    List SteinerForestCopiedAddressSymbol :=
  (copiedAddressOffsetInput input).map copiedAddressBit++copiedAddressBoundary::
    ((copiedAddressRankInput h input).map Sum.inr++[copiedAddressBoundary,copiedAddressBit input.side])

private def copiedAddressOffset (input : SteinerForestCopiedAddressInput) : ℕ :=
  steinerForestCopyRankOffsetFromDimensions input.histories input.root input.side

private def copiedAddressRanks (h : ℕ) (input : SteinerForestCopiedAddressInput) : List ℕ :=
  steinerHistoryPrefixRanks input.vertices h input.labels

/-- Return exactly the copied row and column fields in increasing history depth. -/
def steinerUnaryForestCopiedAddressAnswer (h : ℕ) (input : SteinerForestCopiedAddressInput) :
    List SteinerForestCopiedAddressSymbol :=
  (steinerUnaryForestCopiedRankPairsAnswer (copiedAddressOffset input) input.side (copiedAddressRanks h input)).map Sum.inr

/-- With the original full history count, the computed fields encode the actual copied capacity edges. -/
theorem steinerUnaryForestCopiedAddressAnswer_original {n h : ℕ} (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h) :
    steinerUnaryForestCopiedAddressAnswer h ⟨heightLexBlockCount n h,n,root.val,side,node.val.map Fin.val⟩ =
      (encodeSteinerUnaryForestCopiedRankRows ((steinerForestAncestorAddresses root side node).map
        (fun row => (row.row,row.column)))).map Sum.inr := by
  simp only [steinerUnaryForestCopiedAddressAnswer,steinerUnaryForestCopiedRankPairsAnswer,copiedAddressOffset,copiedAddressRanks,
    steinerForestCopyRankOffsetFromDimensions_original,steinerForestCopiedRankPairs_original]

private abbrev CopiedAddressOffset := steinerUnaryForestCopyRankOffsetMachine
private abbrev CopiedAddressRanks := steinerUnaryHistoryRankScanMachine
private abbrev CopiedAddressPairs := steinerUnaryForestCopiedRankPairsMachine
private instance : Fintype CopiedAddressOffset.Λ := CopiedAddressOffset.ΛFin
private instance : Fintype CopiedAddressOffset.σ := CopiedAddressOffset.σFin
private instance : Fintype CopiedAddressRanks.Λ := CopiedAddressRanks.ΛFin
private instance : Fintype CopiedAddressRanks.σ := CopiedAddressRanks.σFin
private instance : Fintype CopiedAddressPairs.Λ := CopiedAddressPairs.ΛFin
private instance : Fintype CopiedAddressPairs.σ := CopiedAddressPairs.σFin

private inductive CopiedAddressMove where
  | saveOffset | feedOffset | archiveOffset | saveRanks | feedRanks | saveRankResult
  | feedRankResult | feedSide | feedOffsetResult
  deriving DecidableEq

private instance : Fintype CopiedAddressMove where
  elems := {.saveOffset,.feedOffset,.archiveOffset,.saveRanks,.feedRanks,.saveRankResult,.feedRankResult,.feedSide,.feedOffsetResult}
  complete phase := by cases phase <;> decide

private inductive CopiedAddressLabel where
  | move (phase : CopiedAddressMove) | offset (label : CopiedAddressOffset.Λ)
  | ranks (label : CopiedAddressRanks.Λ) | pairs (label : CopiedAddressPairs.Λ) | finish
  deriving Fintype

private abbrev CopiedAddressRegister :=
  Option CopiedAddressSymbol × CopiedAddressOffset.σ × CopiedAddressRanks.σ × CopiedAddressPairs.σ
private abbrev CopiedAddressCode := StackMachineTag.Program (Fin 20) CopiedAddressSymbol CopiedAddressLabel CopiedAddressRegister

private def copiedAddressRegister (seen : Option CopiedAddressSymbol) : CopiedAddressRegister :=
  (seen,CopiedAddressOffset.initialState,CopiedAddressRanks.initialState,CopiedAddressPairs.initialState)
private def copiedAddressInitial := copiedAddressRegister none
private def copiedAddressOffsetLabel : CopiedAddressLabel := .offset CopiedAddressOffset.main
private def copiedAddressRankLabel : CopiedAddressLabel := .ranks CopiedAddressRanks.main
private def copiedAddressPairLabel : CopiedAddressLabel := .pairs CopiedAddressPairs.main

private def copiedAddressOffsetSlots : Fin 8 ↪ Fin 20 := Fin.castLEEmb (by decide)
private def copiedAddressRankSlots : Fin 17 ↪ Fin 20 := Fin.castLEEmb (by decide)
private def copiedAddressPairSlots : Fin 6 ↪ Fin 20 := Fin.castLEEmb (by decide)

private def copiedAddressReadBit : CopiedAddressSymbol → Option Bool
  | Sum.inr (Sum.inr word) => word
  | _ => none

private def copiedAddressOffsetTag : StackMachineTag Bool CopiedAddressSymbol CopiedAddressOffset.Λ CopiedAddressLabel
    CopiedAddressOffset.σ CopiedAddressRegister where
  writeSymbol := copiedAddressBit
  readSymbol := copiedAddressReadBit
  writeLabel := .offset
  writeRegister r := (none,r,CopiedAddressRanks.initialState,CopiedAddressPairs.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def copiedAddressRanksTag : StackMachineTag (Unit ⊕ Option Bool) CopiedAddressSymbol CopiedAddressRanks.Λ CopiedAddressLabel
    CopiedAddressRanks.σ CopiedAddressRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeLabel := .ranks
  writeRegister r := (none,CopiedAddressOffset.initialState,r,CopiedAddressPairs.initialState)
  readRegister r := r.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def copiedAddressPairsTag : StackMachineTag (Unit ⊕ Option Bool) CopiedAddressSymbol CopiedAddressPairs.Λ CopiedAddressLabel
    CopiedAddressPairs.σ CopiedAddressRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeLabel := .pairs
  writeRegister r := (none,CopiedAddressOffset.initialState,CopiedAddressRanks.initialState,r)
  readRegister r := r.2.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def copiedAddressTransfer (source destination : Fin 20) (apart : source ≠ destination)
    (delimiter : Option CopiedAddressSymbol) (insert : List CopiedAddressSymbol) (phase : CopiedAddressMove) (after : CopiedAddressLabel) :
    StackPrefixMove (Fin 20) CopiedAddressSymbol CopiedAddressLabel CopiedAddressRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := some after
  initial := copiedAddressInitial
  record := copiedAddressRegister
  read := Prod.fst
  read_record _ := rfl

private def copiedAddressMove : CopiedAddressMove → StackPrefixMove (Fin 20) CopiedAddressSymbol CopiedAddressLabel CopiedAddressRegister
  | .saveOffset => copiedAddressTransfer 17 18 (by decide) (some copiedAddressBoundary) [] .saveOffset (.move .feedOffset)
  | .feedOffset => copiedAddressTransfer 18 0 (by decide) none [] .feedOffset copiedAddressOffsetLabel
  | .archiveOffset => copiedAddressTransfer 4 19 (by decide) none [] .archiveOffset (.move .saveRanks)
  | .saveRanks => copiedAddressTransfer 17 18 (by decide) (some copiedAddressBoundary) [] .saveRanks (.move .feedRanks)
  | .feedRanks => copiedAddressTransfer 18 0 (by decide) none [] .feedRanks copiedAddressRankLabel
  | .saveRankResult => copiedAddressTransfer 16 18 (by decide) none [] .saveRankResult (.move .feedRankResult)
  | .feedRankResult => copiedAddressTransfer 18 0 (by decide) none [] .feedRankResult (.move .feedSide)
  | .feedSide => copiedAddressTransfer 17 0 (by decide) none [copiedAddressRankBoundary] .feedSide (.move .feedOffsetResult)
  | .feedOffsetResult => copiedAddressTransfer 19 0 (by decide) none [] .feedOffsetResult copiedAddressPairLabel

private def copiedAddressProgram : CopiedAddressLabel → CopiedAddressCode
  | .move phase => (copiedAddressMove phase).code
  | .offset label => StackIndexEmbedding.statement copiedAddressOffsetSlots
      (copiedAddressOffsetTag.returningStatement (.move .archiveOffset) (CopiedAddressOffset.m label))
  | .ranks label => StackIndexEmbedding.statement copiedAddressRankSlots
      (copiedAddressRanksTag.returningStatement (.move .saveRankResult) (CopiedAddressRanks.m label))
  | .pairs label => StackIndexEmbedding.statement copiedAddressPairSlots
      (copiedAddressPairsTag.returningStatement .finish (CopiedAddressPairs.m label))
  | .finish => halt

/-- Compute the offset and all relative ranks natively and feed the live results to the copied pair scan. -/
abbrev steinerUnaryForestCopiedAddressMachine : FinTM2 where
  K := Fin 20
  k₀ := 17
  k₁ := 0
  Γ _ := CopiedAddressSymbol
  Λ := CopiedAddressLabel
  σ := CopiedAddressRegister
  m := copiedAddressProgram
  main := .move .saveOffset
  initialState := copiedAddressInitial

private def copiedAddressTapes (fields : List (Fin 20 × List CopiedAddressSymbol)) : Fin 20 → List CopiedAddressSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def copiedAddressCfg (label : Option CopiedAddressLabel) (fields : List (Fin 20 × List CopiedAddressSymbol)) :
    steinerUnaryForestCopiedAddressMachine.Cfg := ⟨label,copiedAddressInitial,copiedAddressTapes fields⟩

private abbrev CopiedAddressRun (a b : steinerUnaryForestCopiedAddressMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestCopiedAddressMachine.step a (some b) time

private def copiedAddressThen {a b c : steinerUnaryForestCopiedAddressMachine.Cfg} {x y : ℕ}
    (first : CopiedAddressRun a b x) (last : CopiedAddressRun b c y) : CopiedAddressRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def copiedAddressMoveAll (phase : CopiedAddressMove) (word : List CopiedAddressSymbol)
    (before after : List (Fin 20 × List CopiedAddressSymbol)) (delimiter : (copiedAddressMove phase).delimiter = none)
    (input : copiedAddressTapes before (copiedAddressMove phase).source = word)
    (output : (copiedAddressMove phase).afterTapes word [] (copiedAddressTapes before) = copiedAddressTapes after)
    (label : (copiedAddressMove phase).again = .move phase) (init : (copiedAddressMove phase).initial = copiedAddressInitial) :
    CopiedAddressRun (copiedAddressCfg (some (.move phase)) before) (copiedAddressCfg (copiedAddressMove phase).after after)
      (word.length+1) := by
  let part := copiedAddressMove phase
  have start : copiedAddressProgram part.again = part.code := by rw [show part.again = _ from label]; rfl
  have run := part.runAll (host := copiedAddressProgram) start word (copiedAddressTapes before) input delimiter
  rw [show part.afterTapes _ _ _ = _ from output,show part.again = _ from label,show part.initial = _ from init] at run
  exact run

private def copiedAddressSplit (phase : CopiedAddressMove) (word tail : List CopiedAddressSymbol)
    (before after : List (Fin 20 × List CopiedAddressSymbol)) (delimiter : (copiedAddressMove phase).delimiter = some copiedAddressBoundary)
    (clean : copiedAddressBoundary ∉ word)
    (input : copiedAddressTapes before (copiedAddressMove phase).source = word++copiedAddressBoundary::tail)
    (output : (copiedAddressMove phase).afterTapes word (copiedAddressBoundary::tail) (copiedAddressTapes before) = copiedAddressTapes after)
    (label : (copiedAddressMove phase).again = .move phase) (init : (copiedAddressMove phase).initial = copiedAddressInitial) :
    CopiedAddressRun (copiedAddressCfg (some (.move phase)) before) (copiedAddressCfg (copiedAddressMove phase).after after)
      (word.length+1) := by
  let part := copiedAddressMove phase
  have start : copiedAddressProgram part.again = part.code := by rw [show part.again = _ from label]; rfl
  have accept (a : CopiedAddressSymbol) (seen : a ∈ word) : part.accept (some a) = true := by
    have different : a ≠ copiedAddressBoundary := fun same => clean (same ▸ seen)
    simp [part,StackPrefixMove.accept,delimiter,different]
  have stop : part.accept (copiedAddressBoundary::tail).head? = false := by simp [part,StackPrefixMove.accept,delimiter]
  have run := part.run (host := copiedAddressProgram) start word (copiedAddressBoundary::tail) (copiedAddressTapes before) input accept stop
  rw [show part.afterTapes _ _ _ = _ from output,show part.again = _ from label,show part.initial = _ from init] at run
  exact run

private def copiedAddressPrepare (ranks : Bool) (word tail archive : List CopiedAddressSymbol) (clean : copiedAddressBoundary ∉ word) :
    let first := if ranks then CopiedAddressMove.saveRanks else .saveOffset
    let target := if ranks then copiedAddressRankLabel else copiedAddressOffsetLabel
    CopiedAddressRun (copiedAddressCfg (some (.move first)) [(17,word++copiedAddressBoundary::tail),(19,archive)])
      (copiedAddressCfg (some target) [(0,word),(17,tail),(19,archive)]) (2*word.length+2) := by
  let first := if ranks then CopiedAddressMove.saveRanks else .saveOffset
  let next := if ranks then CopiedAddressMove.feedRanks else .feedOffset
  let target := if ranks then copiedAddressRankLabel else copiedAddressOffsetLabel
  let before : List (Fin 20 × List CopiedAddressSymbol) := [(17,word++copiedAddressBoundary::tail),(19,archive)]
  let saved : List (Fin 20 × List CopiedAddressSymbol) := [(17,tail),(18,word.reverse),(19,archive)]
  let ready : List (Fin 20 × List CopiedAddressSymbol) := [(0,word),(17,tail),(19,archive)]
  have splitShape : (copiedAddressMove first).afterTapes word (copiedAddressBoundary::tail) (copiedAddressTapes before) =
      copiedAddressTapes saved := by
    have empty : copiedAddressTapes before 18 = [] := rfl
    have common : Function.update (Function.update (copiedAddressTapes before) 18 word.reverse) 17 tail = copiedAddressTapes saved := by
      funext slot; fin_cases slot <;> rfl
    cases ranks <;> simpa only [first,copiedAddressMove,copiedAddressTransfer,StackPrefixMove.afterTapes,List.nil_append,
      List.append_nil,List.tail_cons,Bool.false_eq_true,ite_false,ite_true,empty] using common
  have save := copiedAddressSplit first word tail before saved (by cases ranks <;> rfl) clean
    (by cases ranks <;> rfl) splitShape (by cases ranks <;> rfl) (by cases ranks <;> rfl)
  have feedShape : (copiedAddressMove next).afterTapes word.reverse [] (copiedAddressTapes saved) = copiedAddressTapes ready := by
    have empty : copiedAddressTapes saved 0 = [] := rfl
    have common : Function.update (Function.update (copiedAddressTapes saved) 0 word) 18 [] = copiedAddressTapes ready := by
      funext slot; fin_cases slot <;> rfl
    cases ranks <;> simpa only [next,copiedAddressMove,copiedAddressTransfer,StackPrefixMove.afterTapes,List.nil_append,
      List.append_nil,List.reverse_reverse,List.tail_nil,Bool.false_eq_true,ite_false,ite_true,empty] using common
  have feed := copiedAddressMoveAll next word.reverse saved ready (by cases ranks <;> rfl) (by cases ranks <;> rfl)
    feedShape (by cases ranks <;> rfl) (by cases ranks <;> rfl)
  rw [show (copiedAddressMove first).after = some (.move next) by cases ranks <;> rfl] at save
  rw [show (copiedAddressMove next).after = some target by cases ranks <;> rfl] at feed
  have run := copiedAddressThen save feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse]
  omega

private def copiedAddressOffsetWord (input : SteinerForestCopiedAddressInput) : List CopiedAddressSymbol :=
  (steinerUnaryForestCopyRankOffsetAnswer input.histories input.root input.side).map copiedAddressBit

private theorem copiedAddressOffset_reverse (input : SteinerForestCopiedAddressInput) :
    (copiedAddressOffsetWord input).reverse = copiedAddressOffsetWord input := by
  change ((List.replicate (copiedAddressOffset input) true).map copiedAddressBit).reverse =
    (List.replicate (copiedAddressOffset input) true).map copiedAddressBit
  simp only [List.map_replicate,List.reverse_replicate]

private noncomputable def copiedAddressRunOffset (input : SteinerForestCopiedAddressInput) (tail : List CopiedAddressSymbol) :
    let raw := copiedAddressOffsetInput input
    CopiedAddressRun (copiedAddressCfg (some copiedAddressOffsetLabel) [(0,raw.map copiedAddressBit),(17,tail),(19,[])])
      (copiedAddressCfg (some (.move .archiveOffset)) [(4,copiedAddressOffsetWord input),(17,tail),(19,[])])
      (steinerUnaryForestCopyRankOffsetClock.eval raw.length) := by
  let raw := copiedAddressOffsetInput input
  let out := steinerUnaryForestCopyRankOffsetAnswer input.histories input.root input.side
  let passive := copiedAddressTapes [(17,tail),(19,[])]
  let returned := CopiedAddressLabel.move .archiveOffset
  have spare (slot : Fin 8) : passive (copiedAddressOffsetSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton copiedAddressOffsetSlots copiedAddressOffsetTag returned passive
    spare (initList CopiedAddressOffset raw) 0 raw copiedAddressOffsetLabel copiedAddressInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton copiedAddressOffsetSlots copiedAddressOffsetTag returned passive
    spare (haltList CopiedAddressOffset out) 4 out returned copiedAddressInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime CopiedAddressOffset raw (some out) (steinerUnaryForestCopyRankOffsetClock.eval raw.length) :=
    steinerUnaryForestCopyRankOffsetMachine_run input.histories input.root input.side
  have run := StackIndexEmbedding.mountedReturn_run copiedAddressOffsetSlots copiedAddressOffsetTag returned passive
    (base := CopiedAddressOffset.m) (host := copiedAddressProgram) (fun _ => rfl) child
  rw [entered,left] at run
  exact run

private def copiedAddressArchiveOffset (input : SteinerForestCopiedAddressInput) (tail : List CopiedAddressSymbol) :
    let out := copiedAddressOffsetWord input
    CopiedAddressRun (copiedAddressCfg (some (.move .archiveOffset)) [(4,out),(17,tail),(19,[])])
      (copiedAddressCfg (some (.move .saveRanks)) [(17,tail),(19,out)]) (out.length+1) := by
  let out := copiedAddressOffsetWord input
  let before : List (Fin 20 × List CopiedAddressSymbol) := [(4,out),(17,tail),(19,[])]
  let after : List (Fin 20 × List CopiedAddressSymbol) := [(17,tail),(19,out)]
  exact copiedAddressMoveAll .archiveOffset out before after rfl rfl (by
    change Function.update (Function.update (copiedAddressTapes before) 19 ([]++out.reverse++[])) 4 [] = _
    rw [List.nil_append,List.append_nil,show out.reverse = out from copiedAddressOffset_reverse input]
    funext slot; fin_cases slot <;> rfl) rfl rfl

private def copiedAddressRankWord (h : ℕ) (input : SteinerForestCopiedAddressInput) : List CopiedAddressSymbol :=
  (steinerUnaryHistoryRankScanAnswer input.vertices h input.labels).map Sum.inr

private noncomputable def copiedAddressRunRanks (h : ℕ) (input : SteinerForestCopiedAddressInput) :
    let raw := copiedAddressRankInput h input
    let side := [copiedAddressBit input.side]
    let offset := copiedAddressOffsetWord input
    CopiedAddressRun (copiedAddressCfg (some copiedAddressRankLabel) [(0,raw.map Sum.inr),(17,side),(19,offset)])
      (copiedAddressCfg (some (.move .saveRankResult)) [(16,copiedAddressRankWord h input),(17,side),(19,offset)])
      ((steinerUnaryHistoryRankScanClock h).eval raw.length) := by
  let raw := copiedAddressRankInput h input
  let out := steinerUnaryHistoryRankScanAnswer input.vertices h input.labels
  let passive := copiedAddressTapes [(17,[copiedAddressBit input.side]),(19,copiedAddressOffsetWord input)]
  let returned := CopiedAddressLabel.move .saveRankResult
  have spare (slot : Fin 17) : passive (copiedAddressRankSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton copiedAddressRankSlots copiedAddressRanksTag returned passive
    spare (initList CopiedAddressRanks raw) 0 raw copiedAddressRankLabel copiedAddressInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton copiedAddressRankSlots copiedAddressRanksTag returned passive
    spare (haltList CopiedAddressRanks out) 16 out returned copiedAddressInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime CopiedAddressRanks raw (some out) ((steinerUnaryHistoryRankScanClock h).eval raw.length) :=
    steinerUnaryHistoryRankScanMachine_run input.vertices h input.labels
  have run := StackIndexEmbedding.mountedReturn_run copiedAddressRankSlots copiedAddressRanksTag returned passive
    (base := CopiedAddressRanks.m) (host := copiedAddressProgram) (fun _ => rfl) child
  rw [entered,left] at run
  exact run

private def copiedAddressPairInput (h : ℕ) (input : SteinerForestCopiedAddressInput) : List (Unit ⊕ Option Bool) :=
  encodeSteinerUnaryForestCopiedRankPairs (copiedAddressOffset input) input.side (copiedAddressRanks h input)

private theorem copiedAddressPairInput_shape (h : ℕ) (input : SteinerForestCopiedAddressInput) :
    (copiedAddressPairInput h input).map Sum.inr =
      copiedAddressOffsetWord input++copiedAddressRankBoundary::copiedAddressBit input.side::copiedAddressRankWord h input := by
  change (List.replicate (copiedAddressOffset input) (Sum.inr (some true) : Unit ⊕ Option Bool)++Sum.inl ()::
    (Sum.inr (some input.side))::steinerUnaryHistoryRankScanAnswer input.vertices h input.labels).map Sum.inr = _
  simp only [List.map_append,List.map_cons,List.map_replicate,copiedAddressOffsetWord]
  change _ = (List.replicate (copiedAddressOffset input) true).map copiedAddressBit++_
  simp only [List.map_replicate]
  rfl

private def copiedAddressPreparePairs (ranks offset : List CopiedAddressSymbol) (side : Bool) (same : offset.reverse = offset) :
    CopiedAddressRun (copiedAddressCfg (some (.move .saveRankResult)) [(16,ranks),(17,[copiedAddressBit side]),(19,offset)])
      (copiedAddressCfg (some copiedAddressPairLabel)
        [(0,offset++copiedAddressRankBoundary::copiedAddressBit side::ranks)]) (2*ranks.length+offset.length+5) := by
  let bit := copiedAddressBit side
  let first : List (Fin 20 × List CopiedAddressSymbol) := [(16,ranks),(17,[bit]),(19,offset)]
  let saved : List (Fin 20 × List CopiedAddressSymbol) := [(17,[bit]),(18,ranks.reverse),(19,offset)]
  let rankReady : List (Fin 20 × List CopiedAddressSymbol) := [(0,ranks),(17,[bit]),(19,offset)]
  let sideReady : List (Fin 20 × List CopiedAddressSymbol) := [(0,copiedAddressRankBoundary::bit::ranks),(19,offset)]
  let ready : List (Fin 20 × List CopiedAddressSymbol) := [(0,offset++copiedAddressRankBoundary::bit::ranks)]
  have save := copiedAddressMoveAll .saveRankResult ranks first saved rfl rfl (by
    change Function.update (Function.update (copiedAddressTapes first) 18 ([]++ranks.reverse++[])) 16 [] = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have feed := copiedAddressMoveAll .feedRankResult ranks.reverse saved rankReady rfl rfl (by
    change Function.update (Function.update (copiedAddressTapes saved) 0 ([]++ranks.reverse.reverse++[])) 18 [] = _
    rw [List.nil_append,List.reverse_reverse,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have addSide := copiedAddressMoveAll .feedSide [bit] rankReady sideReady rfl rfl (by
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have addOffset := copiedAddressMoveAll .feedOffsetResult offset sideReady ready rfl rfl (by
    change Function.update (Function.update (copiedAddressTapes sideReady) 0
      ([]++offset.reverse++copiedAddressRankBoundary::bit::ranks)) 19 [] = _
    rw [List.nil_append,same]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := copiedAddressThen (copiedAddressThen (copiedAddressThen save feed) addSide) addOffset
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse,List.length_cons,List.length_nil]
  omega

private noncomputable def copiedAddressRunPairs (h : ℕ) (input : SteinerForestCopiedAddressInput) :
    let raw := copiedAddressPairInput h input
    let out := steinerUnaryForestCopiedAddressAnswer h input
    CopiedAddressRun (copiedAddressCfg (some copiedAddressPairLabel) [(0,raw.map Sum.inr)])
      (copiedAddressCfg none [(0,out)]) (steinerUnaryForestCopiedRankPairsClock.eval raw.length+1) := by
  let raw := copiedAddressPairInput h input
  let childOut := steinerUnaryForestCopiedRankPairsAnswer (copiedAddressOffset input) input.side (copiedAddressRanks h input)
  let out := steinerUnaryForestCopiedAddressAnswer h input
  let empty := copiedAddressTapes []
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton copiedAddressPairSlots copiedAddressPairsTag .finish empty
    (fun _ => rfl) (initList CopiedAddressPairs raw) 0 raw copiedAddressPairLabel copiedAddressInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton copiedAddressPairSlots copiedAddressPairsTag .finish empty
    (fun _ => rfl) (haltList CopiedAddressPairs childOut) 0 childOut .finish copiedAddressInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime CopiedAddressPairs raw (some childOut) (steinerUnaryForestCopiedRankPairsClock.eval raw.length) :=
    steinerUnaryForestCopiedRankPairsMachine_run (copiedAddressOffset input) input.side (copiedAddressRanks h input)
  have run := StackIndexEmbedding.mountedReturn_run copiedAddressPairSlots copiedAddressPairsTag .finish empty
    (base := CopiedAddressPairs.m) (host := copiedAddressProgram) (fun _ => rfl) child
  rw [entered,left] at run
  have finish : CopiedAddressRun (copiedAddressCfg (some .finish) [(0,out)]) (copiedAddressCfg none [(0,out)]) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact copiedAddressThen run finish

private theorem copiedAddressPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small large order
  change p.eval small ≤ p.eval large
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

private noncomputable def copiedAddressOffsetFrame : Polynomial ℕ :=
  Polynomial.X*(Polynomial.C 2*Polynomial.X+Polynomial.C 1)

/-- The complete pair-scan input fits the framed offset and rank sequence plus its two separators. -/
noncomputable def steinerUnaryForestCopiedAddressInputFrame (h : ℕ) : Polynomial ℕ :=
  copiedAddressOffsetFrame+steinerUnaryHistoryRankScanFrame h+Polynomial.C 2

private theorem copiedAddressInput_size (h : ℕ) (input : SteinerForestCopiedAddressInput) :
    (encodeSteinerUnaryForestCopiedAddress h input).length = (copiedAddressOffsetInput input).length+(copiedAddressRankInput h input).length+3 := by
  simp only [encodeSteinerUnaryForestCopiedAddress,List.length_append,List.length_cons,List.length_map,List.length_nil]
  omega

private theorem copiedAddressOffset_length_le (h : ℕ) (input : SteinerForestCopiedAddressInput) :
    (copiedAddressOffsetWord input).length ≤ copiedAddressOffsetFrame.eval (encodeSteinerUnaryForestCopiedAddress h input).length := by
  have size := copiedAddressInput_size h input
  have source : (copiedAddressOffsetInput input).length ≤ (encodeSteinerUnaryForestCopiedAddress h input).length := by omega
  simp only [copiedAddressOffsetWord,List.length_map]
  have bounded : (steinerUnaryForestCopyRankOffsetAnswer input.histories input.root input.side).length ≤
      copiedAddressOffsetFrame.eval (copiedAddressOffsetInput input).length := by
    simp only [copiedAddressOffsetFrame,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    exact steinerUnaryForestCopyRankOffsetAnswer_length_le input.histories input.root input.side
  exact bounded.trans (copiedAddressPolyMono _ source)

private theorem copiedAddressRank_length_le (h : ℕ) (input : SteinerForestCopiedAddressInput) :
    (copiedAddressRankWord h input).length ≤ (steinerUnaryHistoryRankScanFrame h).eval (encodeSteinerUnaryForestCopiedAddress h input).length := by
  have size := copiedAddressInput_size h input
  have source : (copiedAddressRankInput h input).length ≤ (encodeSteinerUnaryForestCopiedAddress h input).length := by omega
  simp only [copiedAddressRankWord,List.length_map]
  exact (steinerUnaryHistoryRankScanAnswer_length_le input.vertices h input.labels).trans (copiedAddressPolyMono _ source)

private theorem copiedAddressPairInput_length_le (h : ℕ) (input : SteinerForestCopiedAddressInput) :
    (copiedAddressPairInput h input).length ≤ (steinerUnaryForestCopiedAddressInputFrame h).eval (encodeSteinerUnaryForestCopiedAddress h input).length := by
  have size := congrArg List.length (copiedAddressPairInput_shape h input)
  simp only [List.length_map,List.length_append,List.length_cons] at size
  have offset := copiedAddressOffset_length_le h input
  have ranks := copiedAddressRank_length_le h input
  simp only [steinerUnaryForestCopiedAddressInputFrame,Polynomial.eval_add,Polynomial.eval_C]
  omega

/-- The address program charges the three mounted native calculations at the actual field sizes. -/
noncomputable def steinerUnaryForestCopiedAddressClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestCopyRankOffsetClock+steinerUnaryHistoryRankScanClock h+
    steinerUnaryForestCopiedRankPairsClock.comp (steinerUnaryForestCopiedAddressInputFrame h)+
    Polynomial.C 2*(Polynomial.X+steinerUnaryForestCopiedAddressInputFrame h)+Polynomial.C 11

/-- Run the copied offset, rank scan and absolute pair scan on the supplied dimension and label fields. -/
noncomputable def steinerUnaryForestCopiedAddressMachine_run (h : ℕ) (input : SteinerForestCopiedAddressInput) :
    let raw := encodeSteinerUnaryForestCopiedAddress h input
    TM2OutputsInTime steinerUnaryForestCopiedAddressMachine raw (some (steinerUnaryForestCopiedAddressAnswer h input))
      ((steinerUnaryForestCopiedAddressClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestCopiedAddress h input
  let out := steinerUnaryForestCopiedAddressAnswer h input
  let X := raw.length
  let offsetRaw := copiedAddressOffsetInput input
  let rankRaw := copiedAddressRankInput h input
  let offset := copiedAddressOffsetWord input
  let ranks := copiedAddressRankWord h input
  let offsetInput := offsetRaw.map copiedAddressBit
  let rankInput : List CopiedAddressSymbol := rankRaw.map Sum.inr
  let pairInput := copiedAddressPairInput h input
  let side := [copiedAddressBit input.side]
  let next := rankInput++copiedAddressBoundary::side
  have cleanOffset : copiedAddressBoundary ∉ offsetInput := by
    intro present
    obtain ⟨letter,_,same⟩ := List.mem_map.mp present
    cases same
  have cleanRank : copiedAddressBoundary ∉ rankInput := by
    intro present
    obtain ⟨letter,_,same⟩ := List.mem_map.mp present
    cases same
  have prepare := copiedAddressPrepare false offsetInput next [] cleanOffset
  have readOffset := copiedAddressRunOffset input next
  have archive := copiedAddressArchiveOffset input next
  have prepareRanks := copiedAddressPrepare true rankInput side offset cleanRank
  have readRanks := copiedAddressRunRanks h input
  have framed := copiedAddressPreparePairs ranks offset input.side (copiedAddressOffset_reverse input)
  rw [← show pairInput.map Sum.inr = offset++copiedAddressRankBoundary::copiedAddressBit input.side::ranks from
    copiedAddressPairInput_shape h input] at framed
  have paired := copiedAddressRunPairs h input
  have run := copiedAddressThen (copiedAddressThen (copiedAddressThen (copiedAddressThen (copiedAddressThen
    (copiedAddressThen prepare readOffset) archive) prepareRanks) readRanks) framed) paired
  have initial : copiedAddressCfg (some (.move .saveOffset)) [(17,raw),(19,[])] = initList steinerUnaryForestCopiedAddressMachine raw := by
    apply congrArg (TM2.Cfg.mk (some (CopiedAddressLabel.move .saveOffset)) copiedAddressInitial)
    funext slot; fin_cases slot <;> rfl
  have final : copiedAddressCfg none [(0,out)] = haltList steinerUnaryForestCopiedAddressMachine out := by
    apply congrArg (TM2.Cfg.mk none copiedAddressInitial)
    funext slot; fin_cases slot <;> rfl
  change CopiedAddressRun (copiedAddressCfg (some (.move .saveOffset)) [(17,raw),(19,[])]) (copiedAddressCfg none [(0,out)]) _ at run
  rw [initial,final] at run
  have rawSize : X = offsetRaw.length+rankRaw.length+3 := copiedAddressInput_size h input
  have firstTime : steinerUnaryForestCopyRankOffsetClock.eval offsetRaw.length ≤ steinerUnaryForestCopyRankOffsetClock.eval X :=
    copiedAddressPolyMono _ (by omega)
  have rankTime : (steinerUnaryHistoryRankScanClock h).eval rankRaw.length ≤ (steinerUnaryHistoryRankScanClock h).eval X :=
    copiedAddressPolyMono _ (by omega)
  have pairTime : steinerUnaryForestCopiedRankPairsClock.eval pairInput.length ≤
      steinerUnaryForestCopiedRankPairsClock.eval ((steinerUnaryForestCopiedAddressInputFrame h).eval X) :=
    copiedAddressPolyMono _ (copiedAddressPairInput_length_le h input)
  have offsetFits : offset.length ≤ copiedAddressOffsetFrame.eval X := copiedAddressOffset_length_le h input
  have rankFits : ranks.length ≤ (steinerUnaryHistoryRankScanFrame h).eval X := copiedAddressRank_length_le h input
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 2*offsetInput.length+2+steinerUnaryForestCopyRankOffsetClock.eval offsetRaw.length+(offset.length+1)+
    (2*rankInput.length+2)+(steinerUnaryHistoryRankScanClock h).eval rankRaw.length+
    (2*ranks.length+offset.length+5)+(steinerUnaryForestCopiedRankPairsClock.eval pairInput.length+1) ≤
      (steinerUnaryForestCopiedAddressClock h).eval X
  simp only [offsetInput,rankInput,List.length_map,steinerUnaryForestCopiedAddressClock,steinerUnaryForestCopiedAddressInputFrame,
    Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  simp only [steinerUnaryForestCopiedAddressInputFrame,Polynomial.eval_add,Polynomial.eval_C] at pairTime
  omega

noncomputable def steinerUnaryForestCopiedAddressMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime (encodeSteinerUnaryForestCopiedAddress h) id (steinerUnaryForestCopiedAddressAnswer h) where
  tm := steinerUnaryForestCopiedAddressMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestCopiedAddressClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestCopiedAddressMachine_run h input

/-- The copied edge records have polynomial length at fixed height. -/
noncomputable def steinerUnaryForestCopiedAddressFrame (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestCopiedRankPairsFrame.comp (steinerUnaryForestCopiedAddressInputFrame h)

theorem steinerUnaryForestCopiedAddressAnswer_length_le (h : ℕ) (input : SteinerForestCopiedAddressInput) :
    (steinerUnaryForestCopiedAddressAnswer h input).length ≤
      (steinerUnaryForestCopiedAddressFrame h).eval (encodeSteinerUnaryForestCopiedAddress h input).length := by
  have base := steinerUnaryForestCopiedRankPairsAnswer_length_le (copiedAddressOffset input) input.side (copiedAddressRanks h input)
  simp only [steinerUnaryForestCopiedAddressAnswer,List.length_map,steinerUnaryForestCopiedAddressFrame,Polynomial.eval_comp]
  exact base.trans (copiedAddressPolyMono _ (copiedAddressPairInput_length_le h input))

end OnlineReachabilityPreservers
