import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerForestSeedReplyFrameMachine
import OnlineReachabilityPreservers.SteinerUnaryForestCopiedRankPairsMachine

/-! Join the copied capacity addresses with the successful native seed replies in depth order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- A successful gate reply with one draw per copied capacity address. -/
structure SteinerForestRankedDrawJoinInput where
  pairs : List (ℕ × ℕ)
  root : List Bool
  draws : List (List Bool)
  suffix : List SteinerGraphSeedStartSymbol
  balanced : pairs.length = draws.length

/-- Match each address with the draw at the same depth. -/
def steinerForestRankedDrawRequests (pairs : List (ℕ × ℕ)) (draws : List (List Bool)) : List SteinerRankedHistoryDraw :=
  List.zipWith (fun (a,b) draw => ⟨a,b,draw⟩) pairs draws

/-- On the original relative ranks these are the precise ranked requests of the tier. -/
theorem steinerForestRankedDrawRequests_original {n h : ℕ} (G : Arcs (Fin n)) (root : Fin n)
    (tier : Fin ((forestScale G h).log2+1)) (side : Bool) (node : HeightNode (Fin n) h) (words : List (List Bool)) :
    steinerForestRankedDrawRequests
      (steinerForestCopiedRankPairs (steinerForestCopyRankOffset n h root.val side) side (steinerHistoryPrefixRanks n h (node.val.map Fin.val)))
      words.tail = (steinerForestRankedTierInputFromLookups h G root tier side node words).requests := by
  rw [steinerForestCopiedRankPairs_original]
  unfold steinerForestRankedDrawRequests steinerForestRankedTierInputFromLookups
  generalize steinerForestAncestorAddresses root side node = addresses
  generalize words.tail = rest
  induction addresses generalizing rest with
  | nil => rfl
  | cons first addresses ih =>
    cases rest with
    | nil => rfl
    | cons draw rest => simp only [List.map_cons,List.zipWith_cons_cons,ih]

/-- A complete batch has exactly one nonroot reply for each original copied address. -/
theorem steinerForestRankedDrawJoin_balanced {n h : ℕ} (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h)
    (words : List (List Bool)) (count : words.length = node.val.length+1) :
    (steinerForestCopiedRankPairs (steinerForestCopyRankOffset n h root.val side) side
      (steinerHistoryPrefixRanks n h (node.val.map Fin.val))).length = words.tail.length := by
  rw [steinerForestCopiedRankPairs_original,List.length_map,steinerForestAncestorAddresses_length,List.length_tail,count]
  omega

abbrev SteinerForestRankedDrawJoinSymbol := Unit ⊕ ((Unit ⊕ Option Bool) ⊕ SteinerForestSeedReplySymbol)
private abbrev RankedJoinSymbol := SteinerForestRankedDrawJoinSymbol

private def rankedJoinDivider : RankedJoinSymbol := Sum.inl ()
private def rankedJoinAddress (a : Unit ⊕ Option Bool) : RankedJoinSymbol := Sum.inr (Sum.inl a)
private def rankedJoinReply (symbol : SteinerForestSeedReplySymbol) : RankedJoinSymbol := Sum.inr (Sum.inr symbol)
private def rankedJoinField (symbol : SteinerSeedLowCellLookupSymbol) : RankedJoinSymbol := rankedJoinReply (Sum.inr (Sum.inr symbol))
private def rankedJoinSeed (symbol : SteinerGraphSeedStartSymbol) : RankedJoinSymbol := rankedJoinField (Sum.inr symbol)
private def rankedJoinBit (bit : Bool) : RankedJoinSymbol := rankedJoinSeed (steinerGraphSeedWordSymbol (some bit))
private def rankedJoinCellEnd : RankedJoinSymbol := rankedJoinSeed (steinerGraphSeedWordSymbol none)
private def rankedJoinReplyEnd : RankedJoinSymbol := rankedJoinField (Sum.inl ())
private def rankedJoinRankEnd : RankedJoinSymbol := rankedJoinAddress (Sum.inl ())
private def rankedJoinRootEnd : RankedJoinSymbol := rankedJoinReply (Sum.inl .rootEnd)

private def rankedJoinRankWord (pairs : List (ℕ × ℕ)) : List RankedJoinSymbol :=
  (encodeSteinerUnaryForestCopiedRankRows pairs).map rankedJoinAddress

private def rankedJoinRootWord (root : List Bool) : List RankedJoinSymbol :=
  rankedJoinReply (Sum.inl .words)::root.map rankedJoinBit

private def rankedJoinDrawWord (draws : List (List Bool)) : List RankedJoinSymbol :=
  (encodeSteinerSeedLowCellLookupReplies draws).map rankedJoinField

private def rankedJoinSuffix (suffix : List SteinerGraphSeedStartSymbol) : List RankedJoinSymbol :=
  rankedJoinSeed steinerGraphSeedEarlyDivider::suffix.map rankedJoinSeed

private def rankedJoinRecords (pairs : List (ℕ × ℕ)) (draws : List (List Bool)) : List RankedJoinSymbol :=
  (encodeSteinerUnaryRankedHistoryDraws (steinerForestRankedDrawRequests pairs draws)).map rankedJoinAddress

/-- The exact copied address stream precedes the complete framed native seed reply. -/
def encodeSteinerUnaryForestRankedDrawJoin (input : SteinerForestRankedDrawJoinInput) : List SteinerForestRankedDrawJoinSymbol :=
  rankedJoinRankWord input.pairs++rankedJoinDivider::
    (steinerForestSeedReplyFrame (.words input.root input.draws input.suffix)).map rankedJoinReply

/-- Keep the root and later seed fields around the precisely framed ranked draws. -/
def steinerUnaryForestRankedDrawJoinAnswer (input : SteinerForestRankedDrawJoinInput) : List SteinerForestRankedDrawJoinSymbol :=
  rankedJoinRootWord input.root++rankedJoinRootEnd::(rankedJoinRecords input.pairs input.draws++rankedJoinSuffix input.suffix)

private theorem rankedJoinReply_parts (root : List Bool) (draws : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol) :
    (steinerForestSeedReplyFrame (.words root draws suffix)).map rankedJoinReply =
      rankedJoinRootWord root++rankedJoinRootEnd::(rankedJoinDrawWord draws++rankedJoinSuffix suffix) := by
  simp only [steinerForestSeedReplyFrame,rankedJoinRootWord,List.map_cons,List.map_append,List.cons_append]
  change rankedJoinReply (Sum.inl .words)::(root.map _ |>.map rankedJoinReply)++rankedJoinRootEnd::
    (((encodeSteinerSeedLowCellLookupReplies draws).map _++_::suffix.map _).map rankedJoinReply) = _
  simp only [List.map_append,List.map_cons,List.map_map,rankedJoinDrawWord,rankedJoinSuffix]
  rfl

private theorem rankedJoinDraw_cons (word : List Bool) (rest : List (List Bool)) :
    rankedJoinDrawWord (word::rest) =
      word.map rankedJoinBit++rankedJoinCellEnd::rankedJoinReplyEnd::rankedJoinDrawWord rest := by
  simp only [rankedJoinDrawWord,encodeSteinerSeedLowCellLookupReplies,List.map_cons,encodeSteinerUnaryForestHistoryBitScanRows,
    List.flatMap_cons,List.map_append,List.map_map,List.append_assoc,List.singleton_append]
  let tag : Unit ⊕ Option Bool → SteinerSeedLowCellLookupSymbol
    | Sum.inl mark => Sum.inl mark
    | Sum.inr option => Sum.inr (steinerGraphSeedWordSymbol option)
  change (((word.map some++[none]).map (Sum.inr : Option Bool → Unit ⊕ Option Bool)).map (rankedJoinField ∘ tag))++
    rankedJoinReplyEnd::_ = _
  simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
  rfl

private def rankedJoinRankHead (pair : ℕ × ℕ) : List RankedJoinSymbol :=
  (List.replicate pair.1 (rankedJoinAddress (Sum.inr (some true))))++rankedJoinAddress (Sum.inr none)::
    (List.replicate pair.2 (rankedJoinAddress (Sum.inr (some true)))++[rankedJoinAddress (Sum.inr none)])

private def rankedJoinDrawDigit (bit : Bool) : RankedJoinSymbol := rankedJoinAddress (Sum.inr (some bit))

private theorem rankedJoinRank_cons (pair : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    rankedJoinRankWord (pair::rest) = rankedJoinRankHead pair++rankedJoinRankEnd::rankedJoinRankWord rest := by
  simp only [rankedJoinRankWord,encodeSteinerUnaryForestCopiedRankRows,List.flatMap_cons,List.map_append]
  change ((List.replicate pair.1 (Sum.inr (some true))++Sum.inr none::
    (List.replicate pair.2 (Sum.inr (some true))++[Sum.inr none,Sum.inl ()])).map rankedJoinAddress)++_ = _
  simp only [rankedJoinRankHead,List.map_append,List.map_cons,List.map_replicate,List.map_nil,List.append_assoc,List.cons_append,
    List.nil_append]
  rfl

private theorem rankedJoinRecords_cons (pair : ℕ × ℕ) (word : List Bool) (pairs : List (ℕ × ℕ)) (draws : List (List Bool)) :
    rankedJoinRecords (pair::pairs) (word::draws) =
      (rankedJoinRankHead pair++rankedJoinRankEnd::(word.map rankedJoinDrawDigit++[rankedJoinRankEnd]))++rankedJoinRecords pairs draws := by
  rcases pair with ⟨a,b⟩
  simp only [rankedJoinRecords,steinerForestRankedDrawRequests,List.zipWith_cons_cons,encodeSteinerUnaryRankedHistoryDraws,
    List.flatMap_cons,List.map_append,List.map_map,List.map_cons,List.map_nil]
  change ((List.replicate a (some true)++none::(List.replicate b (some true)++[none])).map
    (rankedJoinAddress ∘ Sum.inr))++rankedJoinRankEnd::((((word.map some).map Sum.inr).map rankedJoinAddress)++[rankedJoinRankEnd])++_ = _
  simp only [rankedJoinRankHead,List.map_append,List.map_cons,List.map_replicate,List.map_map,List.map_nil,List.append_assoc,
    List.cons_append,List.nil_append]
  rfl

private def rankedJoinReadReplyBit : SteinerForestSeedReplySymbol → Option Bool
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr bit))))) => bit
  | _ => none

private def rankedJoinReadBit : RankedJoinSymbol → Option Bool
  | Sum.inr (Sum.inr r) => rankedJoinReadReplyBit r
  | _ => none

private inductive RankedJoinMove where
  | saveAddresses | feedAddresses | saveRoot | collectAddress | emitRows | emitRoot
  deriving DecidableEq

private instance : Fintype RankedJoinMove where
  elems := {.saveAddresses,.feedAddresses,.saveRoot,.collectAddress,.emitRows,.emitRoot}
  complete phase := by cases phase <;> decide

private inductive RankedJoinLabel where
  | move (phase : RankedJoinMove) | inspect | copyDraw | closeDraw
  deriving Fintype

private abbrev RankedJoinRegister := Option RankedJoinSymbol
private abbrev RankedJoinCode := StackMachineTag.Program (Fin 4) RankedJoinSymbol RankedJoinLabel RankedJoinRegister

private def rankedJoinTransfer (source destination : Fin 4) (apart : source ≠ destination) (delimiter : Option RankedJoinSymbol)
    (insert : List RankedJoinSymbol) (phase : RankedJoinMove) (after : Option RankedJoinLabel) :
    StackPrefixMove (Fin 4) RankedJoinSymbol RankedJoinLabel RankedJoinRegister where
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

private def rankedJoinMove : RankedJoinMove → StackPrefixMove (Fin 4) RankedJoinSymbol RankedJoinLabel RankedJoinRegister
  | .saveAddresses => rankedJoinTransfer 0 1 (by decide) (some rankedJoinDivider) [] .saveAddresses (some (.move .feedAddresses))
  | .feedAddresses => rankedJoinTransfer 1 2 (by decide) none [] .feedAddresses (some (.move .saveRoot))
  | .saveRoot => rankedJoinTransfer 0 3 (by decide) (some rankedJoinRootEnd) [] .saveRoot (some .inspect)
  | .collectAddress => rankedJoinTransfer 2 1 (by decide) (some rankedJoinRankEnd) [rankedJoinRankEnd] .collectAddress (some .copyDraw)
  | .emitRows => rankedJoinTransfer 1 0 (by decide) none [rankedJoinRootEnd] .emitRows (some (.move .emitRoot))
  | .emitRoot => rankedJoinTransfer 3 0 (by decide) none [] .emitRoot none

private def rankedJoinNext (label : RankedJoinLabel) : RankedJoinCode := load (fun _ => none) (goto fun _ => label)

private def rankedJoinProgram : RankedJoinLabel → RankedJoinCode
  | .move phase => (rankedJoinMove phase).code
  | .inspect => pop 2 (fun _ => id) <| branch Option.isSome
      (push 2 (fun seen => seen.getD rankedJoinRankEnd) (rankedJoinNext (.move .collectAddress)))
      (rankedJoinNext (.move .emitRows))
  | .copyDraw => pop 0 (fun _ => id) <|
      branch (fun seen => (seen.bind rankedJoinReadBit).isSome)
        (push 1 (fun seen => rankedJoinAddress (Sum.inr (seen.bind rankedJoinReadBit))) (rankedJoinNext .copyDraw))
        (rankedJoinNext .closeDraw)
  | .closeDraw => pop 0 (fun _ => id) <| push 1 (fun _ => rankedJoinRankEnd) (rankedJoinNext .inspect)

/-- Pair the address and draw streams without examining the saved root or later seed fields. -/
abbrev steinerUnaryForestRankedDrawJoinMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 0
  Γ _ := RankedJoinSymbol
  Λ := RankedJoinLabel
  σ := RankedJoinRegister
  m := rankedJoinProgram
  main := .move .saveAddresses
  initialState := none

private structure RankedJoinBuffers where
  live : List RankedJoinSymbol := []
  output : List RankedJoinSymbol := []
  ranks : List RankedJoinSymbol := []
  root : List RankedJoinSymbol := []

private def rankedJoinTapes (b : RankedJoinBuffers) : Fin 4 → List RankedJoinSymbol := ![b.live,b.output,b.ranks,b.root]

private def rankedJoinCfg (label : Option RankedJoinLabel) (b : RankedJoinBuffers) :
    steinerUnaryForestRankedDrawJoinMachine.Cfg := ⟨label,none,rankedJoinTapes b⟩

private abbrev RankedJoinRun (a b : steinerUnaryForestRankedDrawJoinMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestRankedDrawJoinMachine.step a (some b) time

private def rankedJoinThen {a b c : steinerUnaryForestRankedDrawJoinMachine.Cfg} {x y : ℕ}
    (first : RankedJoinRun a b x) (last : RankedJoinRun b c y) : RankedJoinRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private theorem rankedJoinUpdateLive (b : RankedJoinBuffers) (word : List RankedJoinSymbol) :
    Function.update (rankedJoinTapes b) 0 word = rankedJoinTapes {b with live := word} := by
  funext slot; fin_cases slot <;> rfl

private theorem rankedJoinUpdateOut (b : RankedJoinBuffers) (word : List RankedJoinSymbol) :
    Function.update (rankedJoinTapes b) 1 word = rankedJoinTapes {b with output := word} := by
  funext slot; fin_cases slot <;> rfl

private theorem rankedJoinUpdateRanks (b : RankedJoinBuffers) (word : List RankedJoinSymbol) :
    Function.update (rankedJoinTapes b) 2 word = rankedJoinTapes {b with ranks := word} := by
  funext slot; fin_cases slot <;> rfl

private def rankedJoinSplit (phase : RankedJoinMove) (word tail : List RankedJoinSymbol) (mark : RankedJoinSymbol)
    (before after : RankedJoinBuffers) (delimiter : (rankedJoinMove phase).delimiter = some mark)
    (clean : mark ∉ word) (input : rankedJoinTapes before (rankedJoinMove phase).source = word++mark::tail)
    (result : (rankedJoinMove phase).afterTapes word (mark::tail) (rankedJoinTapes before) = rankedJoinTapes after)
    (label : (rankedJoinMove phase).again = .move phase) (init : (rankedJoinMove phase).initial = none) :
    RankedJoinRun (rankedJoinCfg (some (.move phase)) before) (rankedJoinCfg (rankedJoinMove phase).after after) (word.length+1) := by
  let part := rankedJoinMove phase
  have start : rankedJoinProgram part.again = part.code := by rw [show part.again = _ from label]; rfl
  have allowed (value : RankedJoinSymbol) (seen : value ∈ word) : part.accept (some value) = true := by
    have distinct : value ≠ mark := fun same => clean (same ▸ seen)
    simp [part,StackPrefixMove.accept,delimiter,distinct]
  have stop : part.accept (mark::tail).head? = false := by simp [part,StackPrefixMove.accept,delimiter]
  have run := part.run (host := rankedJoinProgram) start word (mark::tail) (rankedJoinTapes before) input allowed stop
  rw [show part.afterTapes _ _ _ = _ from result,show part.again = _ from label,show part.initial = _ from init] at run
  exact run

private def rankedJoinMoveAll (phase : RankedJoinMove) (word : List RankedJoinSymbol) (before after : RankedJoinBuffers)
    (delimiter : (rankedJoinMove phase).delimiter = none) (input : rankedJoinTapes before (rankedJoinMove phase).source = word)
    (result : (rankedJoinMove phase).afterTapes word [] (rankedJoinTapes before) = rankedJoinTapes after)
    (label : (rankedJoinMove phase).again = .move phase) (init : (rankedJoinMove phase).initial = none) :
    RankedJoinRun (rankedJoinCfg (some (.move phase)) before) (rankedJoinCfg (rankedJoinMove phase).after after) (word.length+1) := by
  let part := rankedJoinMove phase
  have start : rankedJoinProgram part.again = part.code := by rw [show part.again = _ from label]; rfl
  have run := part.runAll (host := rankedJoinProgram) start word (rankedJoinTapes before) input delimiter
  rw [show part.afterTapes _ _ _ = _ from result,show part.again = _ from label,show part.initial = _ from init] at run
  exact run

private theorem rankedJoinAddressClean (pairs : List (ℕ × ℕ)) : rankedJoinDivider ∉ rankedJoinRankWord pairs := by
  intro found
  obtain ⟨word,_,same⟩ := List.mem_map.mp found
  cases same

private theorem rankedJoinRootClean (root : List Bool) : rankedJoinRootEnd ∉ rankedJoinRootWord root := by
  intro found
  rcases List.mem_cons.mp found with first | digits
  · cases first
  · obtain ⟨bit,_,same⟩ := List.mem_map.mp digits
    cases same

private def rankedJoinPrepare (input : SteinerForestRankedDrawJoinInput) :
    let ranks := rankedJoinRankWord input.pairs
    let root := rankedJoinRootWord input.root
    let live := rankedJoinDrawWord input.draws++rankedJoinSuffix input.suffix
    RankedJoinRun (rankedJoinCfg (some (.move .saveAddresses)) {live := encodeSteinerUnaryForestRankedDrawJoin input})
      (rankedJoinCfg (some .inspect) {live := live,ranks := ranks,root := root.reverse}) (2*ranks.length+root.length+3) := by
  let ranks := rankedJoinRankWord input.pairs
  let root := rankedJoinRootWord input.root
  let live := rankedJoinDrawWord input.draws++rankedJoinSuffix input.suffix
  let held := root++rankedJoinRootEnd::live
  let raw := ranks++rankedJoinDivider::held
  let first : RankedJoinBuffers := {live := raw}
  let saved : RankedJoinBuffers := {live := held,output := ranks.reverse}
  let readyRanks : RankedJoinBuffers := {live := held,ranks := ranks}
  let ready : RankedJoinBuffers := {live := live,ranks := ranks,root := root.reverse}
  have saveRanks := rankedJoinSplit .saveAddresses ranks held rankedJoinDivider first saved rfl (rankedJoinAddressClean input.pairs) rfl (by
    change Function.update (Function.update (rankedJoinTapes first) 1 ([]++ranks.reverse++[])) 0 held = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have feedRanks := rankedJoinMoveAll .feedAddresses ranks.reverse saved readyRanks rfl rfl (by
    change Function.update (Function.update (rankedJoinTapes saved) 2 ([]++ranks.reverse.reverse++[])) 1 [] = _
    rw [List.nil_append,List.reverse_reverse,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have saveRoot := rankedJoinSplit .saveRoot root live rankedJoinRootEnd readyRanks ready rfl (rankedJoinRootClean input.root) rfl (by
    change Function.update (Function.update (rankedJoinTapes readyRanks) 3 ([]++root.reverse++[])) 0 live = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := rankedJoinThen (rankedJoinThen saveRanks feedRanks) saveRoot
  have layout : raw = encodeSteinerUnaryForestRankedDrawJoin input := by
    rw [encodeSteinerUnaryForestRankedDrawJoin,rankedJoinReply_parts]
  change RankedJoinRun (rankedJoinCfg (some (.move .saveAddresses)) {live := raw}) (rankedJoinCfg (some .inspect) ready) _ at run
  rw [layout] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse,ranks,root]
  omega

private def rankedJoinInspect (first : RankedJoinSymbol) (b : RankedJoinBuffers) :
    RankedJoinRun (rankedJoinCfg (some .inspect) {b with ranks := first::b.ranks})
      (rankedJoinCfg (some (.move .collectAddress)) {b with ranks := first::b.ranks}) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let current := {b with ranks := first::b.ranks}
  have read : rankedJoinTapes current 2 = first::b.ranks := rfl
  have popped : Function.update (rankedJoinTapes current) 2 b.ranks = rankedJoinTapes b := by
    funext slot; fin_cases slot <;> rfl
  change some (TM2.stepAux (rankedJoinProgram .inspect) none (rankedJoinTapes current)) = _
  simp only [rankedJoinProgram,TM2.stepAux,read,List.head?_cons,List.tail_cons,id_eq,Option.isSome_some,Bool.cond_true,
    popped,Option.getD_some,rankedJoinUpdateRanks,rankedJoinNext]
  rfl

private def rankedJoinInspectEnd (b : RankedJoinBuffers) (empty : b.ranks = []) :
    RankedJoinRun (rankedJoinCfg (some .inspect) b) (rankedJoinCfg (some (.move .emitRows)) b) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have read : rankedJoinTapes b 2 = [] := empty
  have unchanged : Function.update (rankedJoinTapes b) 2 [] = rankedJoinTapes b :=
    (congrArg (Function.update (rankedJoinTapes b) 2) read.symm).trans (Function.update_eq_self _ _)
  change some (TM2.stepAux (rankedJoinProgram .inspect) none (rankedJoinTapes b)) = _
  simp only [rankedJoinProgram,TM2.stepAux,read,List.head?_nil,List.tail_nil,id_eq,Option.isSome_none,Bool.cond_false,
    unchanged,rankedJoinNext]
  rfl

private def rankedJoinCopyBits (bits : List Bool) (b : RankedJoinBuffers) :
    RankedJoinRun (rankedJoinCfg (some .copyDraw) {b with live := bits.map rankedJoinBit++rankedJoinCellEnd::b.live})
      (rankedJoinCfg (some .closeDraw) {b with output := (bits.map rankedJoinDrawDigit).reverse++b.output}) (bits.length+1) := by
  induction bits generalizing b with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    let current := {b with live := rankedJoinCellEnd::b.live}
    have read : rankedJoinTapes current 0 = rankedJoinCellEnd::b.live := rfl
    have popped : Function.update (rankedJoinTapes current) 0 b.live = rankedJoinTapes b := by
      funext slot; fin_cases slot <;> rfl
    change some (TM2.stepAux (rankedJoinProgram .copyDraw) none (rankedJoinTapes current)) = _
    simp only [rankedJoinProgram,TM2.stepAux,read,List.head?_cons,List.tail_cons,id_eq,popped,rankedJoinNext]
    rfl
  | cons bit bits ih =>
    let tail := bits.map rankedJoinBit++rankedJoinCellEnd::b.live
    let current := {b with live := rankedJoinBit bit::tail}
    let next := {b with live := tail,output := rankedJoinDrawDigit bit::b.output}
    have step : RankedJoinRun (rankedJoinCfg (some .copyDraw) current) (rankedJoinCfg (some .copyDraw) next) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      have read : rankedJoinTapes current 0 = rankedJoinBit bit::tail := rfl
      change some (TM2.stepAux (rankedJoinProgram .copyDraw) none (rankedJoinTapes current)) = _
      simp only [rankedJoinProgram,TM2.stepAux,read,List.head?_cons,List.tail_cons,id_eq,
        rankedJoinUpdateLive,rankedJoinUpdateOut,rankedJoinNext]
      rfl
    have run := rankedJoinThen step (ih {b with output := rankedJoinDrawDigit bit::b.output})
    simpa only [current,tail,List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,List.nil_append,Nat.add_comm 1] using run

private def rankedJoinClose (b : RankedJoinBuffers) :
    RankedJoinRun (rankedJoinCfg (some .closeDraw) {b with live := rankedJoinReplyEnd::b.live})
      (rankedJoinCfg (some .inspect) {b with output := rankedJoinRankEnd::b.output}) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let current := {b with live := rankedJoinReplyEnd::b.live}
  have read : rankedJoinTapes current 0 = rankedJoinReplyEnd::b.live := rfl
  have popped : Function.update (rankedJoinTapes current) 0 b.live = rankedJoinTapes b := by
    funext slot; fin_cases slot <;> rfl
  change some (TM2.stepAux (rankedJoinProgram .closeDraw) none (rankedJoinTapes current)) = _
  simp only [rankedJoinProgram,TM2.stepAux,read,List.tail_cons,popped,rankedJoinUpdateOut,rankedJoinNext]
  rfl

private def rankedJoinInspectHeader (header : List RankedJoinSymbol) (b : RankedJoinBuffers) :
    let ranks := header++rankedJoinRankEnd::b.ranks
    RankedJoinRun (rankedJoinCfg (some .inspect) {b with ranks := ranks})
      (rankedJoinCfg (some (.move .collectAddress)) {b with ranks := ranks}) 1 := by
  cases header with
  | nil => exact rankedJoinInspect rankedJoinRankEnd b
  | cons first rest => exact rankedJoinInspect first {b with ranks := rest++rankedJoinRankEnd::b.ranks}

private theorem rankedJoinRankHead_clean (pair : ℕ × ℕ) : rankedJoinRankEnd ∉ rankedJoinRankHead pair := by
  simp [rankedJoinRankHead,rankedJoinRankEnd,rankedJoinAddress,List.mem_replicate]

private def rankedJoinOneRecord (pair : ℕ × ℕ) (word : List Bool) : List RankedJoinSymbol :=
  rankedJoinRankHead pair++rankedJoinRankEnd::(word.map rankedJoinDrawDigit++[rankedJoinRankEnd])

private def rankedJoinLoopBuffers (pairs : List (ℕ × ℕ)) (draws : List (List Bool)) (root suffix written : List RankedJoinSymbol) :
    RankedJoinBuffers where
  live := rankedJoinDrawWord draws++suffix
  ranks := rankedJoinRankWord pairs
  output := written.reverse
  root := root.reverse

private def rankedJoinStep (pair : ℕ × ℕ) (word : List Bool) (pairs : List (ℕ × ℕ)) (draws : List (List Bool))
    (root suffix written : List RankedJoinSymbol) :
    RankedJoinRun (rankedJoinCfg (some .inspect) (rankedJoinLoopBuffers (pair::pairs) (word::draws) root suffix written))
      (rankedJoinCfg (some .inspect) (rankedJoinLoopBuffers pairs draws root suffix (written++rankedJoinOneRecord pair word)))
      ((rankedJoinRankHead pair).length+word.length+4) := by
  let clean := rankedJoinLoopBuffers pairs draws root suffix written
  let head := rankedJoinRankHead pair
  let full := word.map rankedJoinBit++rankedJoinCellEnd::rankedJoinReplyEnd::clean.live
  let base := {clean with live := full}
  let before := {base with ranks := head++rankedJoinRankEnd::clean.ranks}
  let ranked := {base with output := [rankedJoinRankEnd]++head.reverse++clean.output}
  let afterBits := {ranked with live := rankedJoinReplyEnd::clean.live}
  let copied := {afterBits with output := (word.map rankedJoinDrawDigit).reverse++ranked.output}
  have inspect := rankedJoinInspectHeader head base
  have accept := rankedJoinSplit .collectAddress head clean.ranks rankedJoinRankEnd before ranked rfl (rankedJoinRankHead_clean pair) rfl (by
    change Function.update (Function.update (rankedJoinTapes before) 1
      ([rankedJoinRankEnd]++head.reverse++clean.output)) 2 clean.ranks = _
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have bits := rankedJoinCopyBits word afterBits
  have close := rankedJoinClose {copied with live := clean.live}
  have run := rankedJoinThen (rankedJoinThen (rankedJoinThen inspect accept) bits) close
  have initial : before = rankedJoinLoopBuffers (pair::pairs) (word::draws) root suffix written := by
    simp only [before,base,full,head,clean,rankedJoinLoopBuffers,rankedJoinRank_cons,rankedJoinDraw_cons,List.append_assoc,List.cons_append]
  let last := {copied with live := clean.live,output := rankedJoinRankEnd::copied.output}
  have final : last = rankedJoinLoopBuffers pairs draws root suffix (written++rankedJoinOneRecord pair word) := by
    simp only [last,copied,afterBits,ranked,base,head,clean,rankedJoinLoopBuffers,rankedJoinOneRecord,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.append_assoc,List.cons_append]
  change RankedJoinRun (rankedJoinCfg (some .inspect) before) (rankedJoinCfg (some .inspect) last) _ at run
  rw [initial,final] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [head]
  omega

private def rankedJoinFinish (root suffix written : List RankedJoinSymbol) :
    RankedJoinRun (rankedJoinCfg (some .inspect) (rankedJoinLoopBuffers [] [] root suffix written))
      (rankedJoinCfg none {live := root++rankedJoinRootEnd::(written++suffix)}) (written.length+root.length+3) := by
  let before := rankedJoinLoopBuffers [] [] root suffix written
  let middle : RankedJoinBuffers := {live := rankedJoinRootEnd::(written++suffix),root := root.reverse}
  let final : RankedJoinBuffers := {live := root++rankedJoinRootEnd::(written++suffix)}
  have inspect := rankedJoinInspectEnd before rfl
  have rows := rankedJoinMoveAll .emitRows written.reverse before middle rfl rfl (by
    change Function.update (Function.update (rankedJoinTapes before) 0
      ([rankedJoinRootEnd]++written.reverse.reverse++suffix)) 1 [] = _
    rw [List.reverse_reverse,List.append_assoc,List.singleton_append]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have out := rankedJoinMoveAll .emitRoot root.reverse middle final rfl rfl (by
    change Function.update (Function.update (rankedJoinTapes middle) 0 ([]++root.reverse.reverse++middle.live)) 3 [] = _
    rw [List.nil_append,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := rankedJoinThen (rankedJoinThen inspect rows) out
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse]
  omega

private theorem rankedJoinRecords_append (pair : ℕ × ℕ) (word : List Bool) (pairs : List (ℕ × ℕ)) (draws : List (List Bool)) :
    rankedJoinRecords (pair::pairs) (word::draws) = rankedJoinOneRecord pair word++rankedJoinRecords pairs draws :=
  rankedJoinRecords_cons pair word pairs draws

private def rankedJoinLoop (pairs : List (ℕ × ℕ)) (draws : List (List Bool)) (same : pairs.length = draws.length)
    (root suffix written : List RankedJoinSymbol) :
    let all := written++rankedJoinRecords pairs draws
    RankedJoinRun (rankedJoinCfg (some .inspect) (rankedJoinLoopBuffers pairs draws root suffix written))
      (rankedJoinCfg none {live := root++rankedJoinRootEnd::(all++suffix)})
      ((rankedJoinRankWord pairs).length+(rankedJoinDrawWord draws).length+pairs.length+all.length+root.length+3) := by
  induction pairs generalizing draws written with
  | nil =>
    cases draws with
    | nil =>
      have noRanks : rankedJoinRankWord [] = [] := rfl
      have noDraws : rankedJoinDrawWord [] = [] := rfl
      have noRows : rankedJoinRecords [] [] = [] := rfl
      simpa only [noRanks,noDraws,noRows,List.append_nil,List.length_nil,Nat.zero_add] using rankedJoinFinish root suffix written
    | cons word rest => simp at same
  | cons pair pairs ih =>
    cases draws with
    | nil => simp at same
    | cons word draws =>
      have step := rankedJoinStep pair word pairs draws root suffix written
      have rest := ih draws (Nat.succ.inj same) (written++rankedJoinOneRecord pair word)
      have all := rankedJoinThen step rest
      rw [rankedJoinRecords_append,← List.append_assoc]
      refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
      simp only [rankedJoinRank_cons,rankedJoinDraw_cons,List.length_append,List.length_cons,List.length_map]
      omega

private theorem rankedJoinLengths (pairs : List (ℕ × ℕ)) (draws : List (List Bool)) (same : pairs.length = draws.length) :
    (rankedJoinRecords pairs draws).length+pairs.length = (rankedJoinRankWord pairs).length+(rankedJoinDrawWord draws).length := by
  induction pairs generalizing draws with
  | nil =>
    cases draws with
    | nil => rfl
    | cons word draws => simp at same
  | cons pair pairs ih =>
    cases draws with
    | nil => simp at same
    | cons word draws =>
      have rest := ih draws (Nat.succ.inj same)
      simp only [rankedJoinRecords_cons,rankedJoinRank_cons,rankedJoinDraw_cons,List.length_append,List.length_cons,
        List.length_map,List.length_nil]
      omega

private theorem rankedJoinInputLength (input : SteinerForestRankedDrawJoinInput) :
    (encodeSteinerUnaryForestRankedDrawJoin input).length =
      (rankedJoinRankWord input.pairs).length+(rankedJoinRootWord input.root).length+
        (rankedJoinDrawWord input.draws).length+(rankedJoinSuffix input.suffix).length+2 := by
  simp only [encodeSteinerUnaryForestRankedDrawJoin,rankedJoinReply_parts,List.length_append,List.length_cons]
  omega

/-- The gate and later seed fields are retained within the original input length. -/
theorem steinerUnaryForestRankedDrawJoinAnswer_length_le (input : SteinerForestRankedDrawJoinInput) :
    (steinerUnaryForestRankedDrawJoinAnswer input).length ≤ (encodeSteinerUnaryForestRankedDrawJoin input).length := by
  rw [rankedJoinInputLength]
  simp only [steinerUnaryForestRankedDrawJoinAnswer,List.length_append,List.length_cons]
  have exactRows := rankedJoinLengths input.pairs input.draws input.balanced
  omega

/-- Joining all the rows takes linear time in the supplied words. -/
noncomputable def steinerUnaryForestRankedDrawJoinClock : Polynomial ℕ := Polynomial.C 4*Polynomial.X+Polynomial.C 6

/-- The native output replaces only the two parallel streams with the exact interleaved capacity requests. -/
noncomputable def steinerUnaryForestRankedDrawJoinMachine_run (input : SteinerForestRankedDrawJoinInput) :
    let raw := encodeSteinerUnaryForestRankedDrawJoin input
    TM2OutputsInTime steinerUnaryForestRankedDrawJoinMachine raw (some (steinerUnaryForestRankedDrawJoinAnswer input))
      (steinerUnaryForestRankedDrawJoinClock.eval raw.length) := by
  let raw := encodeSteinerUnaryForestRankedDrawJoin input
  let out := steinerUnaryForestRankedDrawJoinAnswer input
  have first := rankedJoinPrepare input
  have rest := rankedJoinLoop input.pairs input.draws input.balanced (rankedJoinRootWord input.root) (rankedJoinSuffix input.suffix) []
  have run := rankedJoinThen first rest
  have init : rankedJoinCfg (some (.move .saveAddresses)) {live := raw} = initList steinerUnaryForestRankedDrawJoinMachine raw := by
    apply congrArg (TM2.Cfg.mk (some (RankedJoinLabel.move .saveAddresses)) none)
    funext slot; fin_cases slot <;> rfl
  have final : rankedJoinCfg none {live := out} = haltList steinerUnaryForestRankedDrawJoinMachine out := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot; fin_cases slot <;> rfl
  change RankedJoinRun (rankedJoinCfg (some (.move .saveAddresses)) {live := raw}) (rankedJoinCfg none {live := out}) _ at run
  rw [init,final] at run
  have exactRows := rankedJoinLengths input.pairs input.draws input.balanced
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestRankedDrawJoinClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,List.nil_append,
    rankedJoinInputLength]
  omega

noncomputable def steinerUnaryForestRankedDrawJoinMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestRankedDrawJoin id steinerUnaryForestRankedDrawJoinAnswer where
  tm := steinerUnaryForestRankedDrawJoinMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestRankedDrawJoinClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestRankedDrawJoinMachine_run input

end OnlineReachabilityPreservers
