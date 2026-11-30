import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestSeedQueryFrameMachine
import OnlineReachabilityPreservers.SteinerUnaryForestVertexDecodeMachine

/-! Recover the full original rounding leg from an ordered copied-vertex index. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The enumeration supplies a vertex count, a trial and tier, and one forest vertex rank. -/
structure SteinerForestRoundingLegIndex where
  vertices : ℕ
  trial : ℕ
  tier : ℕ
  rank : ℕ
  deriving DecidableEq

private abbrev RoundingLegSymbol := SteinerSeedLowCellLookupSymbol
private def roundingLegBoundary : RoundingLegSymbol := Sum.inl ()
private def roundingLegTally : RoundingLegSymbol := Sum.inr (steinerGraphSeedWordSymbol (some true))
private def roundingLegBit (b : Bool) : RoundingLegSymbol := Sum.inr (steinerGraphSeedWordSymbol (some b))
private def roundingLegTallies (count : ℕ) : List RoundingLegSymbol := List.replicate count roundingLegTally

private def roundingLegVertexWire : Option Bool → RoundingLegSymbol
  | none => roundingLegBoundary
  | some true => roundingLegTally
  | some false => steinerForestSeedPositionRankWire (Sum.inl ())

private def roundingLegReadVertex : RoundingLegSymbol → Option (Option Bool)
  | .inl _ => some none
  | .inr (.inr (.inl false)) => some (some false)
  | .inr (.inr (.inr (.inr (some true)))) => some (some true)
  | _ => none

/-- The trial and tier precede the original unary vertex decoder packet. -/
def encodeSteinerUnaryForestRoundingLeg (h : ℕ) (input : SteinerForestRoundingLegIndex) : List SteinerSeedLowCellLookupSymbol :=
  roundingLegTallies input.trial++roundingLegBoundary::(roundingLegTallies input.tier++roundingLegBoundary::
    (encodeSteinerUnaryForestVertexInput h input.vertices input.rank).map roundingLegVertexWire)

/-- Recover the exact root, side and history in the common leg coordinate format. -/
def steinerUnaryForestRoundingLegAnswer (h : ℕ) (input : SteinerForestRoundingLegIndex) : List SteinerSeedLowCellLookupSymbol :=
  let fields := steinerForestRankFields input.vertices h input.rank
  encodeSteinerForestSeedLegCoordinates ⟨input.trial,fields.root,input.tier,fields.outward,fields.history⟩

/-- At a copied vertex the saved fields are exactly the original leg coordinates. -/
theorem steinerUnaryForestRoundingLegAnswer_original {n h : ℕ} (trial tier : ℕ) (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h) :
    let rank := (steinerForestNetworkIndex n h (forestNetworkCopy (heightCopy root side node))).val
    steinerUnaryForestRoundingLegAnswer h ⟨n,trial,tier,rank⟩ =
      encodeSteinerForestSeedLegCoordinates ⟨trial,root.val,tier,side,node.val.map Fin.val⟩ := by
  intro rank
  change encodeSteinerForestSeedLegCoordinates ⟨trial,(steinerForestRankFields n h rank).root,tier,
    (steinerForestRankFields n h rank).outward,(steinerForestRankFields n h rank).history⟩ = _
  dsimp only [rank]
  rw [steinerForestRankFields_index]
  rfl

private theorem roundingLegVertexFields (h n rank : ℕ) :
    steinerUnaryForestVertexAnswer h n rank = encodeSteinerUnaryForestVertexFields (steinerForestRankFields n h rank) := by
  let digits := steinerForestRankIndices n (heightLexBlockCount n h) rank
  have side : digits.side < 2 := Nat.mod_lt _ (by decide)
  have same : (if digits.side == 1 then 1 else 0) = digits.side := by
    have two : digits.side = 0 ∨ digits.side = 1 := by omega
    rcases two with zero | one <;> simp [*]
  rw [steinerForestRankFields_fromIndices]
  change (List.replicate digits.layer (some true)++none::(List.replicate digits.root (some true)++none::
    (List.replicate digits.side (some true)++[none])))++encodeSteinerUnaryHistoryLabels (steinerUnrankHeightHistory n h digits.history) =
    (List.replicate digits.layer (some true)++none::(List.replicate digits.root (some true)++none::
    (List.replicate (if digits.side == 1 then 1 else 0) (some true)++[none])))++encodeSteinerUnaryHistoryLabels (steinerUnrankHeightHistory n h digits.history)
  rw [same]

private def roundingLegLabelWord (history : List ℕ) : List RoundingLegSymbol :=
  (encodeSteinerUnaryHistoryLabels history).map roundingLegVertexWire

private theorem roundingLegLabelsAsRanks (history : List ℕ) : roundingLegLabelWord history =
    (encodeSteinerUnaryHistoryRankWords history).map steinerForestSeedPositionRankWire := by
  induction history with
  | nil => rfl
  | cons label rest ih =>
    have ranks : encodeSteinerUnaryHistoryRankWords (label::rest) =
        (List.replicate label (Sum.inr (some true) : Unit ⊕ Option Bool)++[Sum.inl ()])++encodeSteinerUnaryHistoryRankWords rest := rfl
    rw [ranks]
    change (List.replicate label (some true)++some false::encodeSteinerUnaryHistoryLabels rest).map roundingLegVertexWire =
      ((List.replicate label (Sum.inr (some true) : Unit ⊕ Option Bool)++[Sum.inl ()])++encodeSteinerUnaryHistoryRankWords rest).map
        steinerForestSeedPositionRankWire
    simp only [List.map_append,List.map_cons,List.map_replicate,List.append_assoc,List.cons_append,List.nil_append]
    change List.replicate label roundingLegTally ++ steinerForestSeedPositionRankWire (Sum.inl ()) :: roundingLegLabelWord rest =
      List.replicate label roundingLegTally ++ steinerForestSeedPositionRankWire (Sum.inl ()) ::
        (encodeSteinerUnaryHistoryRankWords rest).map steinerForestSeedPositionRankWire
    rw [ih]

private abbrev RoundingLegVertex := steinerUnaryForestVertexDecodeMachine
private instance : Fintype RoundingLegVertex.Λ := RoundingLegVertex.ΛFin
private instance : Fintype RoundingLegVertex.σ := RoundingLegVertex.σFin

private inductive RoundingLegMove where
  | saveTrial | saveTier | saveRoot | emitTier | emitRoot | emitTrial
  deriving DecidableEq

private instance : Fintype RoundingLegMove where
  elems := {.saveTrial,.saveTier,.saveRoot,.emitTier,.emitRoot,.emitTrial}
  complete move := by cases move <;> decide

private inductive RoundingLegLabel where
  | move (part : RoundingLegMove) | vertex (label : RoundingLegVertex.Λ) | skipLayer | readSide
  deriving Fintype

private abbrev RoundingLegRegister := Option RoundingLegSymbol × RoundingLegVertex.σ
private abbrev RoundingLegCode := StackMachineTag.Program (Fin 25) RoundingLegSymbol RoundingLegLabel RoundingLegRegister

private def roundingLegRegister (seen : Option RoundingLegSymbol) : RoundingLegRegister := (seen,RoundingLegVertex.initialState)
private def roundingLegInitial := roundingLegRegister none
private def roundingLegVertexLabel : RoundingLegLabel := .vertex RoundingLegVertex.main
private def roundingLegSlots : Fin 22 ↪ Fin 25 := Fin.castLEEmb (by decide)

private def roundingLegVertexTag : StackMachineTag (Option Bool) RoundingLegSymbol RoundingLegVertex.Λ RoundingLegLabel
    RoundingLegVertex.σ RoundingLegRegister where
  writeSymbol := roundingLegVertexWire
  readSymbol := roundingLegReadVertex
  writeRegister r := (none,r)
  readRegister r := r.2
  writeLabel := .vertex
  read_written_symbol token := by cases token with | none => rfl | some b => cases b <;> rfl
  read_written_register _ := rfl

private def roundingLegTransfer (source destination : Fin 25) (apart : source ≠ destination) (delimiter : Option RoundingLegSymbol)
    (insert : List RoundingLegSymbol) (part : RoundingLegMove) (next : Option RoundingLegLabel) :
    StackPrefixMove (Fin 25) RoundingLegSymbol RoundingLegLabel RoundingLegRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move part
  after := next
  initial := roundingLegInitial
  record := roundingLegRegister
  read := Prod.fst
  read_record _ := rfl

private def roundingLegMove : RoundingLegMove → StackPrefixMove (Fin 25) RoundingLegSymbol RoundingLegLabel RoundingLegRegister
  | .saveTrial => roundingLegTransfer 17 22 (by decide) (some roundingLegBoundary) [] .saveTrial (some (.move .saveTier))
  | .saveTier => roundingLegTransfer 17 23 (by decide) (some roundingLegBoundary) [] .saveTier (some roundingLegVertexLabel)
  | .saveRoot => roundingLegTransfer 21 24 (by decide) (some roundingLegBoundary) [] .saveRoot (some .readSide)
  | .emitTier => roundingLegTransfer 23 21 (by decide) none [roundingLegBoundary] .emitTier (some (.move .emitRoot))
  | .emitRoot => roundingLegTransfer 24 21 (by decide) none [roundingLegBoundary] .emitRoot (some (.move .emitTrial))
  | .emitTrial => roundingLegTransfer 22 21 (by decide) none [] .emitTrial none

private def roundingLegNext (label : RoundingLegLabel) : RoundingLegCode := load (fun _ => roundingLegInitial) (goto fun _ => label)
private def roundingLegPutSide (side : Bool) : RoundingLegCode :=
  push 21 (fun _ => roundingLegBit side) (push 21 (fun _ => roundingLegBoundary) (roundingLegNext (.move .emitTier)))

private def roundingLegProgram : RoundingLegLabel → RoundingLegCode
  | .move part => (roundingLegMove part).code
  | .vertex label => StackIndexEmbedding.statement roundingLegSlots
      (roundingLegVertexTag.returningStatement .skipLayer (RoundingLegVertex.m label))
  | .skipLayer => pop 21 (fun _ => roundingLegRegister) <|
      branch (fun r => decide (r.1 = some roundingLegTally)) (roundingLegNext .skipLayer) (roundingLegNext (.move .saveRoot))
  | .readSide => pop 21 (fun _ => roundingLegRegister) <|
      branch (fun r => decide (r.1 = some roundingLegTally))
        (pop 21 (fun _ => roundingLegRegister) (roundingLegPutSide true)) (roundingLegPutSide false)

/-- Run the native vertex decoder and write its exact leg fields with the supplied trial and tier. -/
abbrev steinerUnaryForestRoundingLegMachine : FinTM2 where
  K := Fin 25
  k₀ := 17
  k₁ := 21
  Γ _ := RoundingLegSymbol
  Λ := RoundingLegLabel
  σ := RoundingLegRegister
  m := roundingLegProgram
  main := .move .saveTrial
  initialState := roundingLegInitial

private def roundingLegTapes (fields : List (Fin 25 × List RoundingLegSymbol)) : Fin 25 → List RoundingLegSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def roundingLegCfg (label : Option RoundingLegLabel) (fields : List (Fin 25 × List RoundingLegSymbol)) :
    steinerUnaryForestRoundingLegMachine.Cfg := ⟨label,roundingLegInitial,roundingLegTapes fields⟩

private abbrev RoundingLegRun (first last : steinerUnaryForestRoundingLegMachine.Cfg) (steps : ℕ) :=
  EvalsToInTime steinerUnaryForestRoundingLegMachine.step first (some last) steps

private def roundingLegThen {a b c : steinerUnaryForestRoundingLegMachine.Cfg} {x y : ℕ}
    (first : RoundingLegRun a b x) (last : RoundingLegRun b c y) : RoundingLegRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def roundingLegTick (label : RoundingLegLabel) (next : Option RoundingLegLabel)
    (before after : List (Fin 25 × List RoundingLegSymbol))
    (transition : TM2.stepAux (roundingLegProgram label) roundingLegInitial (roundingLegTapes before) = roundingLegCfg next after) :
    RoundingLegRun (roundingLegCfg (some label) before) (roundingLegCfg next after) 1 :=
  ⟨⟨1,congrArg some transition⟩,le_rfl⟩

private theorem roundingLegTalliesReverse (count : ℕ) : (roundingLegTallies count).reverse = roundingLegTallies count := by
  simp only [roundingLegTallies,List.reverse_replicate]

private def roundingLegSaveCount (phase : RoundingLegMove) (count : ℕ) (tail : List RoundingLegSymbol)
    (before after : List (Fin 25 × List RoundingLegSymbol))
    (delimiter : (roundingLegMove phase).delimiter = some roundingLegBoundary)
    (input : roundingLegTapes before (roundingLegMove phase).source = roundingLegTallies count++roundingLegBoundary::tail)
    (shape : (roundingLegMove phase).afterTapes (List.replicate count roundingLegTally) (roundingLegBoundary::tail) (roundingLegTapes before) = roundingLegTapes after) :
    RoundingLegRun (roundingLegCfg (some (.move phase)) before) (roundingLegCfg (roundingLegMove phase).after after) (count+1) := by
  let part := roundingLegMove phase
  have label : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = roundingLegInitial := by cases phase <;> rfl
  have entry : roundingLegProgram part.again = part.code := by rw [label]; rfl
  have accepts : part.accept (some roundingLegTally) = true := by simp [StackPrefixMove.accept,show part.delimiter = _ from delimiter,roundingLegTally,roundingLegBoundary]
  have stops : part.accept (roundingLegBoundary::tail).head? = false := by simp [StackPrefixMove.accept,show part.delimiter = _ from delimiter]
  have run := part.runUnary (host := roundingLegProgram) entry roundingLegTally count (roundingLegBoundary::tail)
    (roundingLegTapes before) input accepts stops
  rw [label,initial,show part.afterTapes _ _ _ = _ from shape] at run
  exact run

private def roundingLegPrepare (h : ℕ) (input : SteinerForestRoundingLegIndex) :
    let trial := roundingLegTallies input.trial
    let tier := roundingLegTallies input.tier
    let vertex := (encodeSteinerUnaryForestVertexInput h input.vertices input.rank).map roundingLegVertexWire
    RoundingLegRun (roundingLegCfg (some (.move .saveTrial)) [(17,encodeSteinerUnaryForestRoundingLeg h input)])
      (roundingLegCfg (some roundingLegVertexLabel) [(17,vertex),(22,trial),(23,tier)]) (input.trial+input.tier+2) := by
  let trial := roundingLegTallies input.trial
  let tier := roundingLegTallies input.tier
  let vertex := (encodeSteinerUnaryForestVertexInput h input.vertices input.rank).map roundingLegVertexWire
  let tail := tier++roundingLegBoundary::vertex
  let start : List (Fin 25 × List RoundingLegSymbol) := [(17,trial++roundingLegBoundary::tail)]
  let saved : List (Fin 25 × List RoundingLegSymbol) := [(17,tail),(22,trial)]
  let ready : List (Fin 25 × List RoundingLegSymbol) := [(17,vertex),(22,trial),(23,tier)]
  have saveTrial := roundingLegSaveCount .saveTrial input.trial tail start saved rfl rfl (by
    change Function.update (Function.update (roundingLegTapes start) 22 ([]++trial.reverse++[])) 17 tail = _
    simp only [List.nil_append,List.append_nil,show trial.reverse = trial from roundingLegTalliesReverse input.trial]
    funext slot; fin_cases slot <;> rfl)
  have saveTier := roundingLegSaveCount .saveTier input.tier vertex saved ready rfl rfl (by
    change Function.update (Function.update (roundingLegTapes saved) 23 ([]++tier.reverse++[])) 17 vertex = _
    simp only [List.nil_append,List.append_nil,show tier.reverse = tier from roundingLegTalliesReverse input.tier]
    funext slot; fin_cases slot <;> rfl)
  have run := roundingLegThen saveTrial saveTier
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private noncomputable abbrev roundingLegDecoderClock (h : ℕ) := (steinerUnaryForestVertexDecodeMachine_polytime h).time

private noncomputable def roundingLegRunVertex (h : ℕ) (input : SteinerForestRoundingLegIndex) :
    let raw := encodeSteinerUnaryForestVertexInput h input.vertices input.rank
    let out := steinerUnaryForestVertexAnswer h input.vertices input.rank
    let trial := roundingLegTallies input.trial
    let tier := roundingLegTallies input.tier
    RoundingLegRun (roundingLegCfg (some roundingLegVertexLabel) [(17,raw.map roundingLegVertexWire),(22,trial),(23,tier)])
      (roundingLegCfg (some .skipLayer) [(21,out.map roundingLegVertexWire),(22,trial),(23,tier)]) ((roundingLegDecoderClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestVertexInput h input.vertices input.rank
  let out := steinerUnaryForestVertexAnswer h input.vertices input.rank
  let trial := roundingLegTallies input.trial
  let tier := roundingLegTallies input.tier
  let extra := roundingLegTapes [(22,trial),(23,tier)]
  have spare (slot : Fin 22) : extra (roundingLegSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton roundingLegSlots roundingLegVertexTag .skipLayer extra spare
    (initList RoundingLegVertex raw) 17 raw roundingLegVertexLabel roundingLegInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton roundingLegSlots roundingLegVertexTag .skipLayer extra spare
    (haltList RoundingLegVertex out) 21 out .skipLayer roundingLegInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime RoundingLegVertex raw (some out) ((roundingLegDecoderClock h).eval raw.length) := by
    have checked := (steinerUnaryForestVertexDecodeMachine_polytime h).outputsFun (input.vertices,input.rank)
    change TM2OutputsInTime RoundingLegVertex (raw.map id) (some (out.map id)) ((roundingLegDecoderClock h).eval raw.length) at checked
    simpa only [List.map_id_fun,id_eq] using checked
  have run := StackIndexEmbedding.mountedReturn_run roundingLegSlots roundingLegVertexTag .skipLayer extra
    (base := RoundingLegVertex.m) (host := roundingLegProgram) (fun _ => rfl) child
  rw [entered,left] at run
  exact run

private def roundingLegSideWord (side : Bool) : List RoundingLegSymbol :=
  if side then [roundingLegTally,roundingLegBoundary] else [roundingLegBoundary]

private def roundingLegDecoded (fields : SteinerForestRankFields) : List RoundingLegSymbol :=
  roundingLegTallies fields.layer++roundingLegBoundary::(roundingLegTallies fields.root++roundingLegBoundary::
    (roundingLegSideWord fields.outward++roundingLegLabelWord fields.history))

private theorem roundingLegDecoded_shape (fields : SteinerForestRankFields) :
    (encodeSteinerUnaryForestVertexFields fields).map roundingLegVertexWire = roundingLegDecoded fields := by
  change ((List.replicate fields.layer (some true)++none::(List.replicate fields.root (some true)++none::
    (List.replicate (if fields.outward then 1 else 0) (some true)++[none])))++encodeSteinerUnaryHistoryLabels fields.history).map
      roundingLegVertexWire = _
  simp only [List.map_append,List.map_cons,List.map_replicate,List.append_assoc,List.cons_append,List.nil_append,
    roundingLegDecoded,roundingLegTallies,roundingLegLabelWord,roundingLegSideWord]
  cases fields.outward <;> rfl

private def roundingLegSkipLayer (layer : ℕ) (tail trial tier : List RoundingLegSymbol) :
    RoundingLegRun (roundingLegCfg (some .skipLayer) [(21,roundingLegTallies layer++roundingLegBoundary::tail),(22,trial),(23,tier)])
      (roundingLegCfg (some (.move .saveRoot)) [(21,tail),(22,trial),(23,tier)]) (layer+1) := by
  induction layer with
  | zero =>
    refine roundingLegTick .skipLayer _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some (RoundingLegLabel.move .saveRoot)) roundingLegInitial)
    funext slot; fin_cases slot <;> rfl
  | succ layer ih =>
    let rest := roundingLegTallies layer++roundingLegBoundary::tail
    have tick : RoundingLegRun (roundingLegCfg (some .skipLayer) [(21,roundingLegTally::rest),(22,trial),(23,tier)])
        (roundingLegCfg (some .skipLayer) [(21,rest),(22,trial),(23,tier)]) 1 := by
      refine roundingLegTick .skipLayer _ _ _ ?_
      apply congrArg (TM2.Cfg.mk (some RoundingLegLabel.skipLayer) roundingLegInitial)
      funext slot; fin_cases slot <;> rfl
    simpa only [rest,roundingLegTallies,List.replicate_succ,List.cons_append,Nat.add_comm 1] using roundingLegThen tick ih

private def roundingLegReadSide (side : Bool) (labels trial tier root : List RoundingLegSymbol) :
    RoundingLegRun (roundingLegCfg (some .readSide) [(21,roundingLegSideWord side++labels),(22,trial),(23,tier),(24,root)])
      (roundingLegCfg (some (.move .emitTier)) [(21,roundingLegBoundary::roundingLegBit side::labels),(22,trial),(23,tier),(24,root)]) 1 := by
  cases side <;> refine roundingLegTick .readSide _ _ _ ?_
  all_goals apply congrArg (TM2.Cfg.mk (some (RoundingLegLabel.move .emitTier)) roundingLegInitial)
  all_goals funext slot; fin_cases slot <;> rfl

private def roundingLegMoveAll (phase : RoundingLegMove) (word : List RoundingLegSymbol) (before after : List (Fin 25 × List RoundingLegSymbol))
    (delimiter : (roundingLegMove phase).delimiter = none)
    (input : roundingLegTapes before (roundingLegMove phase).source = word)
    (shape : (roundingLegMove phase).afterTapes word [] (roundingLegTapes before) = roundingLegTapes after) :
    RoundingLegRun (roundingLegCfg (some (.move phase)) before) (roundingLegCfg (roundingLegMove phase).after after) (word.length+1) := by
  let part := roundingLegMove phase
  have label : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = roundingLegInitial := by cases phase <;> rfl
  have on : roundingLegProgram part.again = part.code := by rw [label]; rfl
  have run := part.runAll (host := roundingLegProgram) on word (roundingLegTapes before) input delimiter
  rw [label,initial,show part.afterTapes _ _ _ = _ from shape] at run
  exact run

private theorem roundingLegAnswer_shape (trial root tier : ℕ) (side : Bool) (labels : List ℕ) :
    encodeSteinerForestSeedLegCoordinates ⟨trial,root,tier,side,labels⟩ =
      roundingLegTallies trial++roundingLegBoundary::(roundingLegTallies root++roundingLegBoundary::
        (roundingLegTallies tier++roundingLegBoundary::roundingLegBit side::roundingLegLabelWord labels)) := by
  rw [roundingLegLabelsAsRanks]
  cases side <;> rfl

private def roundingLegAssemble (fields : SteinerForestRankFields) (trial tier : ℕ) :
    let tr := roundingLegTallies trial
    let t := roundingLegTallies tier
    let out := encodeSteinerForestSeedLegCoordinates ⟨trial,fields.root,tier,fields.outward,fields.history⟩
    RoundingLegRun (roundingLegCfg (some .skipLayer) [(21,roundingLegDecoded fields),(22,tr),(23,t)])
      (roundingLegCfg none [(21,out)]) (fields.layer+2*fields.root+trial+tier+6) := by
  let tr := roundingLegTallies trial
  let t := roundingLegTallies tier
  let r := roundingLegTallies fields.root
  let labels := roundingLegLabelWord fields.history
  let side := roundingLegSideWord fields.outward++labels
  let tail := r++roundingLegBoundary::side
  let converted := roundingLegBoundary::roundingLegBit fields.outward::labels
  let withTier := roundingLegBoundary::(t++converted)
  let withRoot := roundingLegBoundary::(r++withTier)
  let final := encodeSteinerForestSeedLegCoordinates ⟨trial,fields.root,tier,fields.outward,fields.history⟩
  let first : List (Fin 25 × List RoundingLegSymbol) := [(21,tail),(22,tr),(23,t)]
  let saved : List (Fin 25 × List RoundingLegSymbol) := [(21,side),(22,tr),(23,t),(24,r)]
  let picked : List (Fin 25 × List RoundingLegSymbol) := [(21,converted),(22,tr),(23,t),(24,r)]
  let tiered : List (Fin 25 × List RoundingLegSymbol) := [(21,withTier),(22,tr),(24,r)]
  let rooted : List (Fin 25 × List RoundingLegSymbol) := [(21,withRoot),(22,tr)]
  have skip := roundingLegSkipLayer fields.layer tail tr t
  have save := roundingLegSaveCount .saveRoot fields.root side first saved rfl rfl (by
    change Function.update (Function.update (roundingLegTapes first) 24 ([]++r.reverse++[])) 21 side = _
    simp only [List.nil_append,List.append_nil,show r.reverse = r from roundingLegTalliesReverse fields.root]
    funext slot; fin_cases slot <;> rfl)
  have pick := roundingLegReadSide fields.outward labels tr t r
  have addTier := roundingLegMoveAll .emitTier t picked tiered rfl rfl (by
    change Function.update (Function.update (roundingLegTapes picked) 21 ([roundingLegBoundary]++t.reverse++converted)) 23 [] = _
    simp only [List.singleton_append,show t.reverse = t from roundingLegTalliesReverse tier]
    funext slot; fin_cases slot <;> rfl)
  have addRoot := roundingLegMoveAll .emitRoot r tiered rooted rfl rfl (by
    change Function.update (Function.update (roundingLegTapes tiered) 21 ([roundingLegBoundary]++r.reverse++withTier)) 24 [] = _
    simp only [List.singleton_append,show r.reverse = r from roundingLegTalliesReverse fields.root]
    funext slot; fin_cases slot <;> rfl)
  have addTrial := roundingLegMoveAll .emitTrial tr rooted [(21,final)] rfl rfl (by
    change Function.update (Function.update (roundingLegTapes rooted) 21 ([]++tr.reverse++withRoot)) 22 [] = _
    simp only [List.nil_append,show tr.reverse = tr from roundingLegTalliesReverse trial,final,roundingLegAnswer_shape]
    funext slot; fin_cases slot <;> rfl)
  have run := roundingLegThen (roundingLegThen (roundingLegThen (roundingLegThen (roundingLegThen skip save) pick) addTier) addRoot) addTrial
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [tr,t,r,roundingLegTallies,List.length_replicate]
  omega

private theorem roundingLegPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b smaller
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left smaller _))

private theorem roundingLegDecoderInputLength (h vertices rank : ℕ) :
    (encodeSteinerUnaryForestVertexInput h vertices rank).length = vertices+h+rank+2 := by
  change (List.replicate vertices (some true)++some false::(List.replicate h (some true)++some false::List.replicate rank (some true))).length = _
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem roundingLegInputLength (h : ℕ) (input : SteinerForestRoundingLegIndex) :
    (encodeSteinerUnaryForestRoundingLeg h input).length =
      input.trial+input.tier+(encodeSteinerUnaryForestVertexInput h input.vertices input.rank).length+2 := by
  simp only [encodeSteinerUnaryForestRoundingLeg,roundingLegTallies,List.length_append,List.length_cons,List.length_replicate,List.length_map]
  omega

private theorem roundingLegFieldsSize (h : ℕ) (input : SteinerForestRoundingLegIndex) :
    let fields := steinerForestRankFields input.vertices h input.rank
    fields.layer+fields.root+(roundingLegLabelWord fields.history).length ≤ input.rank := by
  let fields := steinerForestRankFields input.vertices h input.rank
  have decoded : (steinerUnaryForestVertexAnswer h input.vertices input.rank).map roundingLegVertexWire = roundingLegDecoded fields := by
    rw [roundingLegVertexFields,roundingLegDecoded_shape]
  have size := congrArg List.length decoded
  simp only [roundingLegDecoded,roundingLegTallies,List.length_append,List.length_cons,List.length_replicate,List.length_map] at size
  have bound := steinerUnaryForestVertexAnswer_length_le h input.vertices input.rank
  have side : 1 ≤ (roundingLegSideWord fields.outward).length := by cases fields.outward <;> decide
  change fields.layer+fields.root+(roundingLegLabelWord fields.history).length ≤ input.rank
  omega

/-- Decoding takes polynomial time and rearranging the unary fields adds at most twice the input length. -/
noncomputable def steinerUnaryForestRoundingLegClock (h : ℕ) : Polynomial ℕ := roundingLegDecoderClock h+Polynomial.C 2*Polynomial.X

noncomputable def steinerUnaryForestRoundingLegMachine_run (h : ℕ) (input : SteinerForestRoundingLegIndex) :
    let raw := encodeSteinerUnaryForestRoundingLeg h input
    let out := steinerUnaryForestRoundingLegAnswer h input
    TM2OutputsInTime steinerUnaryForestRoundingLegMachine raw (some out) ((steinerUnaryForestRoundingLegClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestRoundingLeg h input
  let out := steinerUnaryForestRoundingLegAnswer h input
  let vertex := encodeSteinerUnaryForestVertexInput h input.vertices input.rank
  let fields := steinerForestRankFields input.vertices h input.rank
  let tr := roundingLegTallies input.trial
  let t := roundingLegTallies input.tier
  have prepare := roundingLegPrepare h input
  have decode := roundingLegRunVertex h input
  have assemble := roundingLegAssemble fields input.trial input.tier
  have shape : (steinerUnaryForestVertexAnswer h input.vertices input.rank).map roundingLegVertexWire = roundingLegDecoded fields := by
    rw [roundingLegVertexFields,roundingLegDecoded_shape]
  change RoundingLegRun (roundingLegCfg (some .skipLayer) [(21,roundingLegDecoded fields),(22,tr),(23,t)]) (roundingLegCfg none [(21,out)]) _ at assemble
  rw [← shape] at assemble
  have run := roundingLegThen (roundingLegThen prepare decode) assemble
  have init : roundingLegCfg (some (.move .saveTrial)) [(17,raw)] = initList steinerUnaryForestRoundingLegMachine raw := by
    apply congrArg (TM2.Cfg.mk (some (RoundingLegLabel.move .saveTrial)) roundingLegInitial)
    funext slot; fin_cases slot <;> rfl
  have halt : roundingLegCfg none [(21,out)] = haltList steinerUnaryForestRoundingLegMachine out := by
    apply congrArg (TM2.Cfg.mk none roundingLegInitial)
    funext slot; fin_cases slot <;> rfl
  change RoundingLegRun (roundingLegCfg (some (.move .saveTrial)) [(17,raw)]) (roundingLegCfg none [(21,out)]) _ at run
  rw [init,halt] at run
  have source : raw.length = input.trial+input.tier+vertex.length+2 := roundingLegInputLength h input
  have vertexSize : vertex.length = input.vertices+h+input.rank+2 := roundingLegDecoderInputLength h input.vertices input.rank
  have decodedTime : (roundingLegDecoderClock h).eval vertex.length ≤ (roundingLegDecoderClock h).eval raw.length :=
    roundingLegPolyMono _ (by omega)
  have fieldsSize : fields.layer+fields.root+(roundingLegLabelWord fields.history).length ≤ input.rank := roundingLegFieldsSize h input
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change input.trial+input.tier+2+(roundingLegDecoderClock h).eval vertex.length+
    (fields.layer+2*fields.root+input.trial+input.tier+6) ≤ (steinerUnaryForestRoundingLegClock h).eval raw.length
  simp only [steinerUnaryForestRoundingLegClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- The native run at a copied index supplies the exact original coordinates to the tier program. -/
noncomputable def steinerUnaryForestRoundingLegMachine_run_original {n h : ℕ} (trial tier : ℕ) (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h) :
    let rank := (steinerForestNetworkIndex n h (forestNetworkCopy (heightCopy root side node))).val
    let input : SteinerForestRoundingLegIndex := ⟨n,trial,tier,rank⟩
    let raw := encodeSteinerUnaryForestRoundingLeg h input
    TM2OutputsInTime steinerUnaryForestRoundingLegMachine raw (some (encodeSteinerForestSeedLegCoordinates ⟨trial,root.val,tier,side,node.val.map Fin.val⟩))
      ((steinerUnaryForestRoundingLegClock h).eval raw.length) := by
  intro rank input raw
  have run := steinerUnaryForestRoundingLegMachine_run h input
  change TM2OutputsInTime steinerUnaryForestRoundingLegMachine raw (some (steinerUnaryForestRoundingLegAnswer h ⟨n,trial,tier,rank⟩)) _ at run
  rw [steinerUnaryForestRoundingLegAnswer_original trial tier root side node] at run
  exact run

noncomputable def steinerUnaryForestRoundingLegMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime (encodeSteinerUnaryForestRoundingLeg h) id (steinerUnaryForestRoundingLegAnswer h) where
  tm := steinerUnaryForestRoundingLegMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestRoundingLegClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestRoundingLegMachine_run h input

/-- The decoded coordinates fit within the size of the input. -/
theorem steinerUnaryForestRoundingLegAnswer_length_le (h : ℕ) (input : SteinerForestRoundingLegIndex) :
    (steinerUnaryForestRoundingLegAnswer h input).length ≤ (encodeSteinerUnaryForestRoundingLeg h input).length := by
  let fields := steinerForestRankFields input.vertices h input.rank
  have size : fields.layer+fields.root+(roundingLegLabelWord fields.history).length ≤ input.rank := roundingLegFieldsSize h input
  rw [roundingLegInputLength,roundingLegDecoderInputLength]
  change (encodeSteinerForestSeedLegCoordinates ⟨input.trial,fields.root,input.tier,fields.outward,fields.history⟩).length ≤ _
  rw [roundingLegAnswer_shape]
  simp only [roundingLegTallies,List.length_append,List.length_cons,List.length_replicate]
  omega

end OnlineReachabilityPreservers
