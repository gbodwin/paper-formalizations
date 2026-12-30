import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryForestRankedDrawJoinMachine

/-! Frame the complete ranked tier input from the joined draws and the original trace. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

abbrev SteinerForestRankedTierFrameSymbol := Unit ⊕ (SteinerForestRankedTierSymbol ⊕ SteinerForestRankedDrawJoinSymbol)
private abbrev TierFrameSymbol := SteinerForestRankedTierFrameSymbol

private instance : DecidableEq SteinerForestRankedTierSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ SteinerOriginalRankedHistorySymbol))

private instance : DecidableEq SteinerForestRankedDrawJoinSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ ((Unit ⊕ Option Bool) ⊕ SteinerForestSeedReplySymbol)))

private instance : DecidableEq TierFrameSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestRankedTierSymbol ⊕ SteinerForestRankedDrawJoinSymbol)))

private def tierFrameBoundary : TierFrameSymbol := Sum.inl ()
private def tierFrameWorker (symbol : SteinerForestRankedTierSymbol) : TierFrameSymbol := Sum.inr (Sum.inl symbol)
private def tierFrameJoin (symbol : SteinerForestRankedDrawJoinSymbol) : TierFrameSymbol := Sum.inr (Sum.inr symbol)
private def tierFrameHistoryWire (symbol : Unit ⊕ Option Bool) : TierFrameSymbol :=
  tierFrameWorker (Sum.inr (steinerOriginalRankedHistoryWire symbol))
private def tierFrameWord (symbol : Option Bool) : TierFrameSymbol := tierFrameHistoryWire (Sum.inr symbol)
private def tierFrameTally : TierFrameSymbol := tierFrameWord (some true)
private def tierFrameFalse : TierFrameSymbol := tierFrameWord (some false)
private def tierFrameNone : TierFrameSymbol := tierFrameWord none
private def tierFrameHistoryRows : TierFrameSymbol := tierFrameHistoryWire (Sum.inl ())
private def tierFrameHistoryBoundary : TierFrameSymbol := tierFrameWorker (Sum.inr (Sum.inl true))
private def tierFrameGateBoundary : TierFrameSymbol := tierFrameWorker (Sum.inl ())
private def tierFrameTallies (n : ℕ) : List TierFrameSymbol := List.replicate n tierFrameTally
private def tierFrameRootBits (root : List Bool) : List TierFrameSymbol := root.map (tierFrameWord ∘ some)

private def tierFrameReply (symbol : SteinerForestSeedReplySymbol) : TierFrameSymbol :=
  tierFrameJoin (Sum.inr (Sum.inr symbol))
private def tierFrameSeed (symbol : SteinerGraphSeedStartSymbol) : TierFrameSymbol :=
  tierFrameReply (Sum.inr (Sum.inr (Sum.inr symbol)))
private def tierFrameRawBit (bit : Bool) : TierFrameSymbol := tierFrameSeed (steinerGraphSeedWordSymbol (some bit))
private def tierFrameRootStart : TierFrameSymbol := tierFrameReply (Sum.inl .words)
private def tierFrameRootEnd : TierFrameSymbol := tierFrameReply (Sum.inl .rootEnd)
private def tierFrameRawRank (symbol : Unit ⊕ Option Bool) : TierFrameSymbol := tierFrameJoin (Sum.inr (Sum.inl symbol))
private def tierFrameSuffix (suffix : List SteinerGraphSeedStartSymbol) : List TierFrameSymbol :=
  tierFrameSeed steinerGraphSeedEarlyDivider::suffix.map tierFrameSeed

private def tierFrameGraph {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) : List TierFrameSymbol :=
  (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).map (tierFrameWorker ∘ Sum.inr ∘ Sum.inr)

private def tierFrameRequests (input : SteinerForestRankedDrawJoinInput) : List SteinerRankedHistoryDraw :=
  steinerForestRankedDrawRequests input.pairs input.draws

/-- The original graph and arrivals follow the unary proposal width and tier, before the exact joined seed result. -/
def encodeSteinerUnaryForestRankedTierFrame (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (input : SteinerForestRankedDrawJoinInput) : List SteinerForestRankedTierFrameSymbol :=
  tierFrameTallies width++tierFrameBoundary::(tierFrameTallies tier++tierFrameBoundary::
    (tierFrameGraph h graph arrivals++tierFrameBoundary::(steinerUnaryForestRankedDrawJoinAnswer input).map tierFrameJoin))

/-- The gate and original ranked-history input are ready to run. The untouched later seed fields follow a separate boundary. -/
def steinerUnaryForestRankedTierFrameAnswer (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (input : SteinerForestRankedDrawJoinInput) : List SteinerForestRankedTierFrameSymbol :=
  (encodeSteinerUnaryForestRankedTier h graph arrivals ⟨width,tier,tier+1,input.root,tierFrameRequests input⟩).map
    tierFrameWorker++tierFrameBoundary::tierFrameSuffix input.suffix

private theorem tierFrameJoined_parts (input : SteinerForestRankedDrawJoinInput) :
    (steinerUnaryForestRankedDrawJoinAnswer input).map tierFrameJoin =
      tierFrameRootStart::(input.root.map tierFrameRawBit++tierFrameRootEnd::
        ((encodeSteinerUnaryRankedHistoryDraws (tierFrameRequests input)).map tierFrameRawRank++tierFrameSuffix input.suffix)) := by
  let reply (symbol : SteinerForestSeedReplySymbol) : SteinerForestRankedDrawJoinSymbol := Sum.inr (Sum.inr symbol)
  let seed (symbol : SteinerGraphSeedStartSymbol) : SteinerForestRankedDrawJoinSymbol :=
    reply (Sum.inr (Sum.inr (Sum.inr symbol)))
  change ((reply (Sum.inl .words)::input.root.map (fun bit => seed (steinerGraphSeedWordSymbol (some bit))))++
    reply (Sum.inl .rootEnd)::((encodeSteinerUnaryRankedHistoryDraws (tierFrameRequests input)).map (Sum.inr ∘ Sum.inl)++
      seed steinerGraphSeedEarlyDivider::input.suffix.map seed)).map tierFrameJoin = _
  simp only [List.map_append,List.map_cons,List.map_map,List.cons_append,tierFrameSuffix]
  rfl

private theorem tierFrameFactor_cons (factor : ℕ) (rest : List ℕ) :
    encodeSteinerUnaryFactorProduct (factor::rest) =
      (List.replicate factor true++[false])++encodeSteinerUnaryFactorProduct rest := by
  simp only [encodeSteinerUnaryFactorProduct,List.flatMap_cons]
  rfl

private def tierFrameGateFixed : List TierFrameSymbol :=
  [tierFrameFalse,tierFrameFalse,tierFrameTally,tierFrameFalse,tierFrameNone,tierFrameTally,tierFrameNone]

private theorem tierFrameGate_parts (tier : ℕ) (root : List Bool) :
    (encodeSteinerUnaryForestHistoryBitStep (steinerForestRootDrawStep tier root)).map tierFrameWord =
      tierFrameTallies tier++tierFrameGateFixed++tierFrameRootBits root := by
  change ((encodeSteinerUnaryFactorProduct [tier,0,1]).map some++none::([some true]++none::root.map some)).map tierFrameWord = _
  simp only [tierFrameFactor_cons,show encodeSteinerUnaryFactorProduct [] = [] from rfl,List.map_append,List.map_cons,
    List.map_map,List.map_nil,List.map_replicate,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private def tierFrameHistoryHeader (width tier : ℕ) : List TierFrameSymbol :=
  [tierFrameTally]++tierFrameTallies width++[tierFrameFalse]++tierFrameTallies tier++
    [tierFrameFalse,tierFrameHistoryRows]++tierFrameTallies (tier+1)++[tierFrameHistoryRows]

private theorem tierFrameHistoryHeader_parts (width tier : ℕ) :
    (encodeSteinerUnaryForestHistoryBitScan width tier (tier+1,true) []).map tierFrameHistoryWire =
      tierFrameHistoryHeader width tier := by
  change (Sum.inr (some true)::((encodeSteinerUnaryFactorProduct [width,tier]).map (Sum.inr ∘ some)++Sum.inl ()::
    ((List.replicate (tier+1) (Sum.inr (some true)))++[Sum.inl ()]))).map tierFrameHistoryWire = _
  simp only [tierFrameFactor_cons,show encodeSteinerUnaryFactorProduct [] = [] from rfl,List.map_append,List.map_cons,
    List.map_nil,List.map_replicate,List.append_nil,List.append_assoc,List.cons_append,List.nil_append,tierFrameHistoryHeader]; rfl

private theorem tierFrameAnswer_parts (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (input : SteinerForestRankedDrawJoinInput) :
    steinerUnaryForestRankedTierFrameAnswer h graph arrivals width tier input =
      tierFrameTallies tier++tierFrameGateFixed++tierFrameRootBits input.root++tierFrameGateBoundary::
        (tierFrameHistoryHeader width tier++tierFrameHistoryBoundary::
          ((encodeSteinerUnaryRankedHistoryDraws (tierFrameRequests input)).map tierFrameHistoryWire++tierFrameHistoryBoundary::
            (tierFrameGraph h graph arrivals++tierFrameBoundary::tierFrameSuffix input.suffix))) := by
  let gateWire (value : Option Bool) : SteinerForestRankedTierSymbol :=
    Sum.inr (steinerOriginalRankedHistoryWire (Sum.inr value))
  change (((encodeSteinerUnaryForestHistoryBitStep (steinerForestRootDrawStep tier input.root)).map gateWire)++Sum.inl ()::
    (((encodeSteinerUnaryForestHistoryBitScan width tier (tier+1,true) []).map steinerOriginalRankedHistoryWire++Sum.inl true::
      (((encodeSteinerUnaryRankedHistoryDraws (tierFrameRequests input)).map steinerOriginalRankedHistoryWire)++Sum.inl true::
        (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).map Sum.inr)).map Sum.inr)).map tierFrameWorker++
      tierFrameBoundary::tierFrameSuffix input.suffix = _
  simp only [List.map_append,List.map_cons,List.map_map,List.append_assoc,List.cons_append]
  show (encodeSteinerUnaryForestHistoryBitStep (steinerForestRootDrawStep tier input.root)).map tierFrameWord++
    tierFrameGateBoundary::((encodeSteinerUnaryForestHistoryBitScan width tier (tier+1,true) []).map tierFrameHistoryWire++
      tierFrameHistoryBoundary::((encodeSteinerUnaryRankedHistoryDraws (tierFrameRequests input)).map tierFrameHistoryWire++
        tierFrameHistoryBoundary::(tierFrameGraph h graph arrivals++tierFrameBoundary::tierFrameSuffix input.suffix))) = _
  rw [tierFrameGate_parts,tierFrameHistoryHeader_parts]
  simp only [List.append_assoc]

private def tierFrameReadRawBit : SteinerForestSeedReplySymbol → Option Bool
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr bit))))) => bit
  | _ => none

private def tierFrameReadBit : TierFrameSymbol → Option Bool
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr reply))) => tierFrameReadRawBit reply
  | _ => none

private def tierFrameReadRank : TierFrameSymbol → Option (Unit ⊕ Option Bool)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl token))) => some token
  | _ => none

private def tierFrameEarlyMark : TierFrameSymbol := tierFrameSeed steinerGraphSeedEarlyDivider

private def tierFrameRetagSymbol (gate : Bool) (symbol : TierFrameSymbol) : Option TierFrameSymbol :=
  if gate then (tierFrameReadBit symbol).map (tierFrameWord ∘ some)
  else (tierFrameReadRank symbol).map tierFrameHistoryWire

private inductive TierFrameMove where
  | saveWidth | saveTier | saveGraph | markSuffix | emitGraph | emitRows | markParent
  | markHistoryTier | markWidth | emitWidth | markGate | emitGate | emitTier
  deriving DecidableEq

private instance : Fintype TierFrameMove where
  elems := {.saveWidth,.saveTier,.saveGraph,.markSuffix,.emitGraph,.emitRows,.markParent,.markHistoryTier,
    .markWidth,.emitWidth,.markGate,.emitGate,.emitTier}
  complete move := by cases move <;> decide

private inductive TierFrameLabel where
  | move (phase : TierFrameMove) | skipGate | read (gate : Bool) | copy (parent : Bool) | restore (parent : Bool)
  deriving Fintype

private abbrev TierFrameRegister := Option TierFrameSymbol
private abbrev TierFrameCode := StackMachineTag.Program (Fin 7) TierFrameSymbol TierFrameLabel TierFrameRegister

private def tierFrameTransfer (source destination : Fin 7) (apart : source ≠ destination) (delimiter : Option TierFrameSymbol)
    (insert : List TierFrameSymbol) (phase : TierFrameMove) (after : Option TierFrameLabel) :
    StackPrefixMove (Fin 7) TierFrameSymbol TierFrameLabel TierFrameRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def tierFrameMove : TierFrameMove → StackPrefixMove (Fin 7) TierFrameSymbol TierFrameLabel TierFrameRegister
  | .saveWidth => tierFrameTransfer 0 1 (by decide) (some tierFrameBoundary) [] .saveWidth (some (.move .saveTier))
  | .saveTier => tierFrameTransfer 0 2 (by decide) (some tierFrameBoundary) [] .saveTier (some (.move .saveGraph))
  | .saveGraph => tierFrameTransfer 0 3 (by decide) (some tierFrameBoundary) [] .saveGraph (some .skipGate)
  | .markSuffix => tierFrameTransfer 6 0 (by decide) none [tierFrameBoundary] .markSuffix (some (.move .emitGraph))
  | .emitGraph => tierFrameTransfer 3 0 (by decide) none [tierFrameHistoryBoundary] .emitGraph (some (.move .emitRows))
  | .emitRows => tierFrameTransfer 5 0 (by decide) none [tierFrameHistoryBoundary] .emitRows (some (.move .markParent))
  | .markParent => tierFrameTransfer 6 0 (by decide) none [tierFrameHistoryRows] .markParent (some (.copy true))
  | .markHistoryTier => tierFrameTransfer 6 0 (by decide) none [tierFrameFalse,tierFrameHistoryRows,tierFrameTally]
      .markHistoryTier (some (.copy false))
  | .markWidth => tierFrameTransfer 6 0 (by decide) none [tierFrameFalse] .markWidth (some (.move .emitWidth))
  | .emitWidth => tierFrameTransfer 1 0 (by decide) none [tierFrameTally] .emitWidth (some (.move .markGate))
  | .markGate => tierFrameTransfer 6 0 (by decide) none [tierFrameGateBoundary] .markGate (some (.move .emitGate))
  | .emitGate => tierFrameTransfer 4 0 (by decide) none tierFrameGateFixed .emitGate (some (.move .emitTier))
  | .emitTier => tierFrameTransfer 2 0 (by decide) none [] .emitTier none

private def tierFrameCopy (parent : Bool) : StackWordCopy (Fin 7) TierFrameSymbol TierFrameLabel TierFrameRegister where
  source := 2
  scratch := 6
  destination := 0
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy parent
  restore := .restore parent
  after := some (.move (if parent then .markHistoryTier else .markWidth))
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def tierFrameNext (label : TierFrameLabel) : TierFrameCode := load (fun _ => none) (goto fun _ => label)

private def tierFrameReadDestination (gate : Bool) : Fin 7 := if gate then 4 else 5
private def tierFrameReadAfter (gate : Bool) : TierFrameLabel := if gate then .read false else .move .markSuffix

private def tierFrameProgram : TierFrameLabel → TierFrameCode
  | .move phase => (tierFrameMove phase).code
  | .skipGate => pop 0 (fun _ => id) (tierFrameNext (.read true))
  | .read gate => pop 0 (fun _ => id) <|
      branch (fun seen => (seen.bind (tierFrameRetagSymbol gate)).isSome)
        (push (tierFrameReadDestination gate) (fun seen => (seen.bind (tierFrameRetagSymbol gate)).getD tierFrameTally)
          (tierFrameNext (.read gate)))
        (if gate then tierFrameNext (tierFrameReadAfter gate)
          else push 0 (fun seen => seen.getD tierFrameEarlyMark) (tierFrameNext (tierFrameReadAfter gate)))
  | .copy parent => (tierFrameCopy parent).scanCode
  | .restore parent => (tierFrameCopy parent).restorePart.code

/-- Archive the original trace, place the live seed words in the worker alphabet, and assemble the two headers. -/
abbrev steinerUnaryForestRankedTierFrameMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 0
  Γ _ := TierFrameSymbol
  Λ := TierFrameLabel
  σ := TierFrameRegister
  m := tierFrameProgram
  main := .move .saveWidth
  initialState := none

private structure TierFrameBuffers where
  live : List TierFrameSymbol := []
  width : List TierFrameSymbol := []
  tier : List TierFrameSymbol := []
  graph : List TierFrameSymbol := []
  gate : List TierFrameSymbol := []
  rows : List TierFrameSymbol := []
  scratch : List TierFrameSymbol := []

private def tierFrameTapes (b : TierFrameBuffers) : Fin 7 → List TierFrameSymbol :=
  ![b.live,b.width,b.tier,b.graph,b.gate,b.rows,b.scratch]

private def tierFrameCfg (label : Option TierFrameLabel) (buffers : TierFrameBuffers) :
    steinerUnaryForestRankedTierFrameMachine.Cfg := ⟨label,none,tierFrameTapes buffers⟩

private abbrev TierFrameRun (a b : steinerUnaryForestRankedTierFrameMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestRankedTierFrameMachine.step a (some b) time

private def tierFrameThen {a b c : steinerUnaryForestRankedTierFrameMachine.Cfg} {x y : ℕ} (before : TierFrameRun a b x)
    (after : TierFrameRun b c y) : TierFrameRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem tierFrameUpdateLive (b : TierFrameBuffers) (word : List TierFrameSymbol) :
    Function.update (tierFrameTapes b) 0 word = tierFrameTapes {b with live := word} := by
  funext port; fin_cases port <;> rfl

private theorem tierFrameTallies_reverse (n : ℕ) : (tierFrameTallies n).reverse = tierFrameTallies n := by
  simp only [tierFrameTallies,List.reverse_replicate]

private def tierFrameSplit (phase : TierFrameMove) (word suffix : List TierFrameSymbol) (before after : TierFrameBuffers)
    (delimiter : (tierFrameMove phase).delimiter = some tierFrameBoundary) (different : tierFrameBoundary ∉ word)
    (input : tierFrameTapes before (tierFrameMove phase).source = word++tierFrameBoundary::suffix)
    (output : (tierFrameMove phase).afterTapes word (tierFrameBoundary::suffix) (tierFrameTapes before) = tierFrameTapes after)
    (label : (tierFrameMove phase).again = .move phase) (init : (tierFrameMove phase).initial = none) :
    TierFrameRun (tierFrameCfg (some (.move phase)) before) (tierFrameCfg (tierFrameMove phase).after after) (word.length+1) := by
  let part := tierFrameMove phase
  have start : tierFrameProgram part.again = part.code := by rw [show part.again = _ from label]; rfl
  have accept (value : TierFrameSymbol) (seen : value ∈ word) : part.accept (some value) = true := by
    have apart : value ≠ tierFrameBoundary := fun same => different (same ▸ seen)
    simp [part,StackPrefixMove.accept,delimiter,apart]
  have stop : part.accept (tierFrameBoundary::suffix).head? = false := by simp [part,StackPrefixMove.accept,delimiter]
  have run := part.run (host := tierFrameProgram) start word (tierFrameBoundary::suffix) (tierFrameTapes before) input accept stop
  rw [show part.afterTapes _ _ _ = _ from output,show part.again = _ from label,show part.initial = _ from init] at run
  exact run

private def tierFrameMoveAll (phase : TierFrameMove) (word : List TierFrameSymbol) (before after : TierFrameBuffers)
    (delimiter : (tierFrameMove phase).delimiter = none) (input : tierFrameTapes before (tierFrameMove phase).source = word)
    (output : (tierFrameMove phase).afterTapes word [] (tierFrameTapes before) = tierFrameTapes after)
    (label : (tierFrameMove phase).again = .move phase) (init : (tierFrameMove phase).initial = none) :
    TierFrameRun (tierFrameCfg (some (.move phase)) before) (tierFrameCfg (tierFrameMove phase).after after) (word.length+1) := by
  let part := tierFrameMove phase
  have start : tierFrameProgram part.again = part.code := by rw [show part.again = _ from label]; rfl
  have run := part.runAll (host := tierFrameProgram) start word (tierFrameTapes before) input delimiter
  rw [show part.afterTapes _ _ _ = _ from output,show part.again = _ from label,show part.initial = _ from init] at run
  exact run

private def tierFrameSaved (gate : Bool) (b : TierFrameBuffers) : List TierFrameSymbol :=
  if gate then b.gate else b.rows

private def tierFrameSaveInto (gate : Bool) (b : TierFrameBuffers) (word : List TierFrameSymbol) : TierFrameBuffers :=
  if gate then {b with gate := word} else {b with rows := word}

private theorem tierFrameUpdateSaved (gate : Bool) (b : TierFrameBuffers) (word : List TierFrameSymbol) :
    Function.update (tierFrameTapes b) (tierFrameReadDestination gate) word = tierFrameTapes (tierFrameSaveInto gate b word) := by
  cases gate <;> funext port <;> fin_cases port <;> rfl

private def tierFrameRetag {A : Type} (gate : Bool) (raw ready : A → TierFrameSymbol)
    (wireCorrect : ∀ a, tierFrameRetagSymbol gate (raw a) = some (ready a)) (boundary : TierFrameSymbol)
    (stops : tierFrameRetagSymbol gate boundary = none) (word : List A) (b : TierFrameBuffers) :
    let live := if gate then b.live else boundary::b.live
    TierFrameRun (tierFrameCfg (some (.read gate)) {b with live := word.map raw++boundary::b.live})
      (tierFrameCfg (some (tierFrameReadAfter gate)) (tierFrameSaveInto gate {b with live := live}
        ((word.map ready).reverse++tierFrameSaved gate b))) (word.length+1) := by
  induction word generalizing b with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    let first := {b with live := boundary::b.live}
    have read : tierFrameTapes first 0 = boundary::b.live := rfl
    change some (TM2.stepAux (tierFrameProgram (.read gate)) none (tierFrameTapes first)) = _
    simp only [tierFrameProgram,TM2.stepAux,read,List.head?_cons,List.tail_cons,id_eq,Option.bind_some,stops,Option.isSome_none,
      Bool.cond_false,tierFrameNext,tierFrameUpdateLive]
    cases gate with
    | false =>
      simp only [Bool.false_eq_true,ite_false,TM2.stepAux,Option.getD_some,tierFrameUpdateLive]
      rfl
    | true => rfl
  | cons item word ih =>
    let tail := word.map raw++boundary::b.live
    let first := {b with live := raw item::tail}
    let next := tierFrameSaveInto gate {b with live := tail} (ready item::tierFrameSaved gate b)
    have tick : TierFrameRun (tierFrameCfg (some (.read gate)) first) (tierFrameCfg (some (.read gate)) next) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      have read : tierFrameTapes first 0 = raw item::tail := rfl
      change some (TM2.stepAux (tierFrameProgram (.read gate)) none (tierFrameTapes first)) = _
      simp only [tierFrameProgram,TM2.stepAux,read,List.head?_cons,List.tail_cons,id_eq,Option.bind_some,wireCorrect,Option.isSome_some,
        Bool.cond_true,Option.getD_some,tierFrameNext,tierFrameUpdateLive,tierFrameUpdateSaved]
      cases gate <;> rfl
    have rest := ih (tierFrameSaveInto gate b (ready item::tierFrameSaved gate b))
    cases gate with
    | false =>
      have run := tierFrameThen tick rest
      simpa only [first,tail,tierFrameSaveInto,tierFrameSaved,List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.length_cons,List.nil_append,Nat.add_comm 1,Bool.false_eq_true,ite_false] using run
    | true =>
      have run := tierFrameThen tick rest
      simpa only [first,tail,tierFrameSaveInto,tierFrameSaved,List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.length_cons,List.nil_append,Nat.add_comm 1,ite_true] using run

private def tierFrameSkip (b : TierFrameBuffers) :
    TierFrameRun (tierFrameCfg (some .skipGate) {b with live := tierFrameRootStart::b.live})
      (tierFrameCfg (some (.read true)) b) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let first := {b with live := tierFrameRootStart::b.live}
  have read : tierFrameTapes first 0 = tierFrameRootStart::b.live := rfl
  have state : Function.update (tierFrameTapes first) 0 b.live = tierFrameTapes b := by
    funext port; fin_cases port <;> rfl
  change some (TM2.stepAux (tierFrameProgram .skipGate) none (tierFrameTapes first)) = _
  simp only [tierFrameProgram,TM2.stepAux,read,List.tail_cons,state,tierFrameNext]
  rfl

private theorem tierFrameTallies_clean (n : ℕ) : tierFrameBoundary ∉ tierFrameTallies n := by
  intro seen
  have wrong : tierFrameBoundary = tierFrameTally := List.eq_of_mem_replicate seen
  cases wrong

private theorem tierFrameGraph_clean (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) :
    tierFrameBoundary ∉ tierFrameGraph h graph arrivals := by
  intro seen
  obtain ⟨symbol,_,same⟩ := List.mem_map.mp seen
  cases same

private def tierFrameParsed (width tier : ℕ) (source : List TierFrameSymbol) (input : SteinerForestRankedDrawJoinInput) :
    TierFrameBuffers where
  live := tierFrameSuffix input.suffix
  width := tierFrameTallies width
  tier := tierFrameTallies tier
  graph := source.reverse
  gate := (tierFrameRootBits input.root).reverse
  rows := ((encodeSteinerUnaryRankedHistoryDraws (tierFrameRequests input)).map tierFrameHistoryWire).reverse

private def tierFrameParse (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (input : SteinerForestRankedDrawJoinInput) :
    let context := tierFrameGraph h graph arrivals
    let rows := encodeSteinerUnaryRankedHistoryDraws (tierFrameRequests input)
    TierFrameRun (tierFrameCfg (some (.move .saveWidth)) {live := encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier input})
      (tierFrameCfg (some (.move .markSuffix)) (tierFrameParsed width tier context input))
      (width+tier+context.length+input.root.length+rows.length+6) := by
  let context := tierFrameGraph h graph arrivals
  let rows := encodeSteinerUnaryRankedHistoryDraws (tierFrameRequests input)
  let held := rows.map tierFrameRawRank++tierFrameSuffix input.suffix
  let rawGate := input.root.map tierFrameRawBit++tierFrameRootEnd::held
  let packet := tierFrameRootStart::rawGate
  let withGraph := context++tierFrameBoundary::packet
  let withTier := tierFrameTallies tier++tierFrameBoundary::withGraph
  let raw := tierFrameTallies width++tierFrameBoundary::withTier
  let first : TierFrameBuffers := {live := raw}
  let savedWidth : TierFrameBuffers := {live := withTier,width := tierFrameTallies width}
  let savedTier := {savedWidth with tier := tierFrameTallies tier,live := withGraph}
  let savedGraph := {savedTier with graph := context.reverse,live := packet}
  let beforeGate := {savedGraph with live := rawGate}
  let afterGate := {beforeGate with gate := (tierFrameRootBits input.root).reverse,live := held}
  have getWidth := tierFrameSplit .saveWidth (tierFrameTallies width) withTier first savedWidth rfl (tierFrameTallies_clean width) rfl (by
    change Function.update (Function.update (tierFrameTapes first) 1 ([]++(tierFrameTallies width).reverse++[])) 0 withTier = _
    rw [List.nil_append,List.append_nil,tierFrameTallies_reverse]
    funext port; fin_cases port <;> rfl) rfl rfl
  have getTier := tierFrameSplit .saveTier (tierFrameTallies tier) withGraph savedWidth savedTier rfl (tierFrameTallies_clean tier) rfl (by
    change Function.update (Function.update (tierFrameTapes savedWidth) 2 ([]++(tierFrameTallies tier).reverse++[])) 0 withGraph = _
    rw [List.nil_append,List.append_nil,tierFrameTallies_reverse]
    funext port; fin_cases port <;> rfl) rfl rfl
  have getContext := tierFrameSplit .saveGraph context packet savedTier savedGraph rfl (tierFrameGraph_clean h graph arrivals) rfl (by
    change Function.update (Function.update (tierFrameTapes savedTier) 3 ([]++context.reverse++[])) 0 packet = _
    rw [List.nil_append,List.append_nil]
    funext port; fin_cases port <;> rfl) rfl rfl
  have skip := tierFrameSkip beforeGate
  have getGate := tierFrameRetag true tierFrameRawBit (tierFrameWord ∘ some) (fun _ => rfl) tierFrameRootEnd rfl input.root
    {beforeGate with live := held}
  have gateClear : beforeGate.gate = [] := rfl
  simp only [tierFrameSaveInto,tierFrameSaved,tierFrameReadAfter,ite_true,gateClear,List.append_nil] at getGate
  have getRows := tierFrameRetag false tierFrameRawRank tierFrameHistoryWire (fun _ => rfl) tierFrameEarlyMark rfl rows
    {afterGate with live := input.suffix.map tierFrameSeed}
  have rowsClear : afterGate.rows = [] := rfl
  simp only [tierFrameSaveInto,tierFrameSaved,tierFrameReadAfter,Bool.false_eq_true,ite_false,rowsClear,List.append_nil] at getRows
  have run := tierFrameThen (tierFrameThen (tierFrameThen (tierFrameThen (tierFrameThen getWidth getTier) getContext) skip) getGate) getRows
  have shape : raw = encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier input := by
    rw [encodeSteinerUnaryForestRankedTierFrame,tierFrameJoined_parts]
  change TierFrameRun (tierFrameCfg (some (.move .saveWidth)) {live := raw})
    (tierFrameCfg (some (.move .markSuffix)) (tierFrameParsed width tier context input)) _ at run
  rw [shape] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [tierFrameTallies,List.length_replicate,context,rows]
  omega

private def tierFrameCopyTier (parent : Bool) (tier : ℕ) (b : TierFrameBuffers)
    (source : b.tier = tierFrameTallies tier) (scratch : b.scratch = []) :
    TierFrameRun (tierFrameCfg (some (.copy parent)) b)
      (tierFrameCfg (tierFrameCopy parent).after {b with live := tierFrameTallies tier++b.live}) (2*tier+2) := by
  have ready : tierFrameTapes b (tierFrameCopy parent).source = tierFrameTallies tier := source
  have run := (tierFrameCopy parent).run (host := tierFrameProgram) rfl rfl (tierFrameTallies tier) (tierFrameTapes b) ready scratch
  have exactTapes : Function.update (tierFrameTapes b) (tierFrameCopy parent).destination
      ((tierFrameTallies tier).reverse++tierFrameTapes b (tierFrameCopy parent).destination) =
      tierFrameTapes {b with live := tierFrameTallies tier++b.live} := by
    change Function.update (tierFrameTapes b) 0 ((tierFrameTallies tier).reverse++b.live) = _
    rw [tierFrameTallies_reverse,tierFrameUpdateLive]
  rw [exactTapes,show (tierFrameTallies tier).length = tier from List.length_replicate] at run
  exact run

private def tierFrameEmit (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (input : SteinerForestRankedDrawJoinInput) :
    let context := tierFrameGraph h graph arrivals
    let rows := encodeSteinerUnaryRankedHistoryDraws (tierFrameRequests input)
    TierFrameRun (tierFrameCfg (some (.move .markSuffix)) (tierFrameParsed width tier context input))
      (tierFrameCfg none {live := steinerUnaryForestRankedTierFrameAnswer h graph arrivals width tier input})
      (width+5*tier+context.length+input.root.length+rows.length+14) := by
  let context := tierFrameGraph h graph arrivals
  let root := tierFrameRootBits input.root
  let rows := (encodeSteinerUnaryRankedHistoryDraws (tierFrameRequests input)).map tierFrameHistoryWire
  let wide := tierFrameTallies width
  let tall := tierFrameTallies tier
  let parsed := tierFrameParsed width tier context input
  let archive := {parsed with live := tierFrameBoundary::parsed.live}
  let withContext := {archive with graph := [],live := tierFrameHistoryBoundary::(context++archive.live)}
  let withRows := {withContext with rows := [],live := tierFrameHistoryBoundary::(rows++withContext.live)}
  let parent := {withRows with live := tierFrameHistoryRows::withRows.live}
  let parentCopied := {parent with live := tall++parent.live}
  let tierMarker := {parentCopied with live := [tierFrameFalse,tierFrameHistoryRows,tierFrameTally]++parentCopied.live}
  let tierCopied := {tierMarker with live := tall++tierMarker.live}
  let widthMarker := {tierCopied with live := tierFrameFalse::tierCopied.live}
  let header := {widthMarker with width := [],live := [tierFrameTally]++wide++widthMarker.live}
  let gateMarker := {header with live := tierFrameGateBoundary::header.live}
  let gate := {gateMarker with gate := [],live := tierFrameGateFixed++root++gateMarker.live}
  let done := {gate with tier := [],live := tall++gate.live}
  have markArchive := tierFrameMoveAll .markSuffix [] parsed archive rfl rfl (by funext port; fin_cases port <;> rfl) rfl rfl
  have feedContext := tierFrameMoveAll .emitGraph context.reverse archive withContext rfl rfl (by
    change Function.update (Function.update (tierFrameTapes archive) 0 ([tierFrameHistoryBoundary]++context.reverse.reverse++archive.live)) 3 [] = _
    rw [List.reverse_reverse,List.append_assoc,List.singleton_append]
    funext port; fin_cases port <;> rfl) rfl rfl
  have feedRows := tierFrameMoveAll .emitRows rows.reverse withContext withRows rfl rfl (by
    change Function.update (Function.update (tierFrameTapes withContext) 0 ([tierFrameHistoryBoundary]++rows.reverse.reverse++withContext.live)) 5 [] = _
    rw [List.reverse_reverse,List.append_assoc,List.singleton_append]
    funext port; fin_cases port <;> rfl) rfl rfl
  have markedParent := tierFrameMoveAll .markParent [] withRows parent rfl rfl (by funext port; fin_cases port <;> rfl) rfl rfl
  have copyParent := tierFrameCopyTier true tier parent rfl rfl
  have markedTier := tierFrameMoveAll .markHistoryTier [] parentCopied tierMarker rfl rfl (by funext port; fin_cases port <;> rfl) rfl rfl
  have copyTier := tierFrameCopyTier false tier tierMarker rfl rfl
  have markedWidth := tierFrameMoveAll .markWidth [] tierCopied widthMarker rfl rfl (by funext port; fin_cases port <;> rfl) rfl rfl
  have emitWidth := tierFrameMoveAll .emitWidth wide widthMarker header rfl rfl (by
    change Function.update (Function.update (tierFrameTapes widthMarker) 0 ([tierFrameTally]++wide.reverse++widthMarker.live)) 1 [] = _
    rw [show wide.reverse = wide from tierFrameTallies_reverse width]
    funext port; fin_cases port <;> rfl) rfl rfl
  have markedGate := tierFrameMoveAll .markGate [] header gateMarker rfl rfl (by funext port; fin_cases port <;> rfl) rfl rfl
  have emitGate := tierFrameMoveAll .emitGate root.reverse gateMarker gate rfl rfl (by
    change Function.update (Function.update (tierFrameTapes gateMarker) 0 (tierFrameGateFixed++root.reverse.reverse++gateMarker.live)) 4 [] = _
    rw [List.reverse_reverse]
    funext port; fin_cases port <;> rfl) rfl rfl
  have emitTier := tierFrameMoveAll .emitTier tall gate done rfl rfl (by
    change Function.update (Function.update (tierFrameTapes gate) 0 ([]++tall.reverse++gate.live)) 2 [] = _
    rw [List.nil_append,show tall.reverse = tall from tierFrameTallies_reverse tier]
    funext port; fin_cases port <;> rfl) rfl rfl
  have graphRun := tierFrameThen (tierFrameThen markArchive feedContext) feedRows
  have tierRun := tierFrameThen (tierFrameThen (tierFrameThen markedParent copyParent) markedTier) copyTier
  have widthRun := tierFrameThen markedWidth emitWidth
  have gateRun := tierFrameThen (tierFrameThen markedGate emitGate) emitTier
  have run := tierFrameThen (tierFrameThen (tierFrameThen graphRun tierRun) widthRun) gateRun
  have nextTier : tierFrameTallies (tier+1) = tierFrameTally::tall := by
    simp only [tall,tierFrameTallies,List.replicate_succ]
  have answer : done.live = steinerUnaryForestRankedTierFrameAnswer h graph arrivals width tier input := by
    rw [tierFrameAnswer_parts]
    simp only [done,gate,gateMarker,header,widthMarker,tierCopied,tierMarker,parentCopied,parent,withRows,withContext,archive,
      tierFrameHistoryHeader,nextTier,parsed,tierFrameParsed,root,rows,context,tall,wide,List.append_assoc,List.cons_append,List.nil_append]
  change TierFrameRun (tierFrameCfg (some (.move .markSuffix)) parsed) (tierFrameCfg none {live := done.live}) _ at run
  rw [answer] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse,List.length_nil,root,rows,context,tall,wide,tierFrameRootBits,tierFrameTallies,List.length_map,List.length_replicate]
  omega

private theorem tierFrameInputLength (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (input : SteinerForestRankedDrawJoinInput) :
    (encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier input).length =
      width+tier+(tierFrameGraph h graph arrivals).length+input.root.length+
        (encodeSteinerUnaryRankedHistoryDraws (tierFrameRequests input)).length+(tierFrameSuffix input.suffix).length+5 := by
  simp only [encodeSteinerUnaryForestRankedTierFrame,tierFrameJoined_parts,tierFrameTallies,List.length_append,List.length_cons,
    List.length_replicate,List.length_map]
  omega

/-- At fixed height the two gate and history headers take linear space in the original wire length. -/
noncomputable def steinerUnaryForestRankedTierAssemblyFrame : Polynomial ℕ :=
  Polynomial.C 3*Polynomial.X+Polynomial.C 20

theorem steinerUnaryForestRankedTierFrameAnswer_length_le (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (input : SteinerForestRankedDrawJoinInput) :
    (steinerUnaryForestRankedTierFrameAnswer h graph arrivals width tier input).length ≤
      steinerUnaryForestRankedTierAssemblyFrame.eval (encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier input).length := by
  rw [tierFrameAnswer_parts,tierFrameInputLength]
  simp only [steinerUnaryForestRankedTierAssemblyFrame,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    tierFrameHistoryHeader,tierFrameGateFixed,tierFrameRootBits,tierFrameTallies,List.length_append,List.length_cons,
    List.length_nil,List.length_replicate,List.length_map]
  omega

/-- The ranked tier assembler charges a linear number of native transitions. -/
noncomputable def steinerUnaryForestRankedTierFrameClock : Polynomial ℕ :=
  Polynomial.C 6*Polynomial.X+Polynomial.C 20

/-- From the successful joined seed result and original trace, build the exact native tier input. -/
noncomputable def steinerUnaryForestRankedTierFrameMachine_run (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (input : SteinerForestRankedDrawJoinInput) :
    let raw := encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier input
    TM2OutputsInTime steinerUnaryForestRankedTierFrameMachine raw
      (some (steinerUnaryForestRankedTierFrameAnswer h graph arrivals width tier input)) (steinerUnaryForestRankedTierFrameClock.eval raw.length) := by
  let raw := encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier input
  let out := steinerUnaryForestRankedTierFrameAnswer h graph arrivals width tier input
  have parsed := tierFrameParse h graph arrivals width tier input
  have emitted := tierFrameEmit h graph arrivals width tier input
  have run := tierFrameThen parsed emitted
  have initial : tierFrameCfg (some (.move .saveWidth)) {live := raw} = initList steinerUnaryForestRankedTierFrameMachine raw := by
    apply congrArg (TM2.Cfg.mk (some (TierFrameLabel.move .saveWidth)) none)
    funext port; fin_cases port <;> rfl
  have final : tierFrameCfg none {live := out} = haltList steinerUnaryForestRankedTierFrameMachine out := by
    apply congrArg (TM2.Cfg.mk none none)
    funext port; fin_cases port <;> rfl
  change TierFrameRun (tierFrameCfg (some (.move .saveWidth)) {live := raw}) (tierFrameCfg none {live := out}) _ at run
  rw [initial,final] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestRankedTierFrameClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    tierFrameInputLength]
  omega

noncomputable def steinerUnaryForestRankedTierFrameMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × (ℕ × ℕ) × SteinerForestRankedDrawJoinInput =>
        encodeSteinerUnaryForestRankedTierFrame h input.2.1 input.2.2.1 input.2.2.2.1.1 input.2.2.2.1.2 input.2.2.2.2)
      id (fun input => steinerUnaryForestRankedTierFrameAnswer h input.2.1 input.2.2.1 input.2.2.2.1.1 input.2.2.2.1.2 input.2.2.2.2) where
  tm := steinerUnaryForestRankedTierFrameMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestRankedTierFrameClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryForestRankedTierFrameMachine_run h input.2.1 input.2.2.1 input.2.2.2.1.1 input.2.2.2.1.2 input.2.2.2.2

end OnlineReachabilityPreservers
