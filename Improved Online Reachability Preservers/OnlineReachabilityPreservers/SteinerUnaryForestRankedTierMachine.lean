import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRankedHistoryMachine

/-! Include the root draw in the exact native selection of one ranked forest tier leg. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The same running code is used when the initial acceptance decision is already false. -/
theorem steinerForestHistoryBitScan_initial_and (sampleTier tier code : ℕ) (initial : Bool)
    (rows : List (List Bool × List Bool)) :
    steinerForestHistoryBitScan sampleTier tier (code,initial) rows =
      let accept := steinerForestHistoryBitScan sampleTier tier (code,true) rows
      (accept.1,initial && accept.2) := by
  induction rows generalizing code initial with
  | nil => simp [steinerForestHistoryBitScan_nil]
  | cons words rest ih =>
    let next := steinerForestHistoryWidthStep sampleTier tier code
      (binaryWordValue words.1).size (binaryWordValue words.2).size
    change steinerForestHistoryBitScan sampleTier tier (next.1,initial && next.2) rest =
      ((steinerForestHistoryBitScan sampleTier tier (next.1,true && next.2) rest).1,
        initial && (steinerForestHistoryBitScan sampleTier tier (next.1,true && next.2) rest).2)
    rw [ih next.1 (initial && next.2),ih next.1 (true && next.2)]
    simp [Bool.and_assoc]

/-- Unit capacity fixes the parent and child codes to one, giving cutoff two to the tier. -/
def steinerForestRootDrawStep (tier : ℕ) (draw : List Bool) : SteinerForestHistoryBitInput :=
  ⟨tier,0,1,[true],draw⟩

/-- The existing binary evaluator performs the exact independent root activation test. -/
theorem steinerForestRootDrawStep_answer (tier : ℕ) (draw : List Bool) :
    steinerUnaryForestHistoryBitStepAnswer (steinerForestRootDrawStep tier draw) =
      [some (decide (binaryWordValue draw < 2^tier)),some true] := by
  have accept : steinerDyadicWidthAccept tier 1 1 (binaryWordValue draw).size =
      decide (binaryWordValue draw < 2^tier) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,steinerDyadicWidthAccept,ne_eq,Nat.one_ne_zero,not_false_eq_true,
      true_and,Nat.add_le_add_iff_right,steinerForestRootWidthAccept_iff]
  change some (steinerForestHistoryWidthStep tier 0 1 1 (binaryWordValue draw).size).2::[some true] = _
  rw [steinerForestHistoryWidthStep]
  change some (steinerDyadicWidthAccept tier 1 1 (binaryWordValue draw).size)::[some true] = _
  rw [accept]

/-- One tier, initial capacity code, independent root draw, and ranked nonroot draws. -/
structure SteinerForestRankedTierInput where
  sampleTier : ℕ
  tier : ℕ
  parent : ℕ
  rootDraw : List Bool
  requests : List SteinerRankedHistoryDraw
  deriving DecidableEq

abbrev SteinerForestRankedTierSymbol := Unit ⊕ SteinerOriginalRankedHistorySymbol
private abbrev RankedTierSymbol := SteinerForestRankedTierSymbol

private def rankedTierBoundary : RankedTierSymbol := Sum.inl ()

private def rankedTierWire (word : Option Bool) : RankedTierSymbol :=
  Sum.inr (steinerOriginalRankedHistoryWire (Sum.inr word))

private def rankedTierHistory (input : SteinerForestRankedTierInput) (accepted : Bool) :
    SteinerOriginalRankedHistoryInput :=
  ⟨input.sampleTier,input.tier,(input.parent,accepted),input.requests⟩

/-- The root comparison precedes the unmodified original trace and ranked history. -/
def encodeSteinerUnaryForestRankedTier {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerForestRankedTierInput) : List SteinerForestRankedTierSymbol :=
  (encodeSteinerUnaryForestHistoryBitStep (steinerForestRootDrawStep input.tier input.rootDraw)).map rankedTierWire ++
    rankedTierBoundary::(encodeSteinerUnaryForestOriginalRankedHistory h graph arrivals (rankedTierHistory input true)).map Sum.inr

/-- Start the exact history comparison with the independently checked root decision. -/
def steinerUnaryForestRankedTierAnswer {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerForestRankedTierInput) : List SteinerForestRankedTierSymbol :=
  (steinerUnaryForestOriginalRankedHistoryAnswer h graph arrivals
    (rankedTierHistory input (decide (binaryWordValue input.rootDraw < 2^input.tier)))).map Sum.inr

/-- The mathematical tier input uses canonical prefix ranks and every draw of the original sample. -/
def steinerForestRankedTierInput {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h)
    (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (sample : ForestRootSample (Fin n) h (forestScale graph.toFinset h)) : SteinerForestRankedTierInput :=
  ⟨(forestScale graph.toFinset h).log2+1,tier.val,tier.val+1,sample.1.val.bits,
    steinerForestOriginalRankedDraws h root side node (fun point => (sample.2 side point).val.bits)⟩

/-- The canonical result is exactly the paper's conjunction of root activation and leg selection. -/
theorem steinerUnaryForestRankedTierAnswer_original {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h)
    (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (sample : ForestRootSample (Fin n) h (forestScale graph.toFinset h)) :
    let G := graph.toFinset
    let scale := forestScale G h
    let charges := (forestFractionalRun G h arrivals).1
    let clipped := fun point => min (forestLegUnits G charges scale root side point) scale
    steinerUnaryForestRankedTierAnswer h graph arrivals (steinerForestRankedTierInput h graph root side node tier sample) =
      rankedTierWire (some (decide (sample.1.val < 2^tier.val ∧ forestLegSelected G charges scale root tier sample side node))) ::
        List.replicate (steinerHistoryCapacityWidth tier.val clipped node) (rankedTierWire (some true)) := by
  let exponent := (forestScale graph.toFinset h).log2+1
  let first := decide (binaryWordValue sample.1.val.bits < 2^tier.val)
  let rows := steinerRankedHistoryRows (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)
    (steinerForestNetworkSize n h) (steinerForestOriginalRankedDraws h root side node (fun point => (sample.2 side point).val.bits))
  change ((steinerUnaryForestHistoryBitScanAnswer exponent tier.val (tier.val+1,first) rows).map
    steinerOriginalRankedHistoryWire).map Sum.inr = _
  have shape : rows = steinerForestHistoryBitRows node (steinerForestOriginalLegCapacityWord h graph arrivals root side)
      (fun point => (sample.2 side point).val.bits) :=
    steinerRankedHistoryRows_original h graph arrivals root side node _
  have rootValue : first = decide (sample.1.val < 2^tier.val) := by
    unfold first
    rw [steinerUnaryBinaryWord_value]
  rw [steinerUnaryForestHistoryBitScanAnswer,steinerForestHistoryBitScan_initial_and,shape]
  change List.map Sum.inr (List.map steinerOriginalRankedHistoryWire
    (Sum.inr (some (first && (steinerForestOriginalHistoryBitScan h graph arrivals root side node tier sample).2)) ::
      List.replicate (steinerForestOriginalHistoryBitScan h graph arrivals root side node tier sample).1
        (Sum.inr (some true)))) = _
  rw [steinerForestOriginalHistoryBitScan_refines,rootValue]
  simp only [List.map_cons,List.map_replicate,rankedTierWire]
  have joint : (decide (sample.1.val < 2^tier.val) && decide (forestLegSelected graph.toFinset
      (forestFractionalRun graph.toFinset h arrivals).1 (forestScale graph.toFinset h) root tier sample side node)) =
      decide (sample.1.val < 2^tier.val ∧ forestLegSelected graph.toFinset
        (forestFractionalRun graph.toFinset h arrivals).1 (forestScale graph.toFinset h) root tier sample side node) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
  rw [joint]

private abbrev RankedTierRoot := steinerUnaryForestHistoryBitStepMachine
private abbrev RankedTierHistory := steinerUnaryForestOriginalRankedHistoryMachine
private instance : Fintype RankedTierRoot.Λ := RankedTierRoot.ΛFin
private instance : Fintype RankedTierRoot.σ := RankedTierRoot.σFin
private instance : Fintype RankedTierHistory.Λ := RankedTierHistory.ΛFin
private instance : Fintype RankedTierHistory.σ := RankedTierHistory.σFin

private inductive RankedTierLabel where
  | save | feed | root (label : RankedTierRoot.Λ) | install
  | history (label : RankedTierHistory.Λ) | finish
  deriving Fintype

private abbrev RankedTierRegister := Option RankedTierSymbol × RankedTierRoot.σ × RankedTierHistory.σ
private abbrev RankedTierCode := StackMachineTag.Program (Fin 83) RankedTierSymbol RankedTierLabel RankedTierRegister

private def rankedTierRegister (seen : Option RankedTierSymbol) : RankedTierRegister :=
  (seen,RankedTierRoot.initialState,RankedTierHistory.initialState)

private def rankedTierInitial : RankedTierRegister := rankedTierRegister none

private def rankedTierRead : RankedTierSymbol → Option (Option Bool)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr word)))))) => some word
  | _ => none

private def rankedTierRootSlots : Fin 10 ↪ Fin 83 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 83) 82).toEmbedding

private def rankedTierHistorySlots : Fin 81 ↪ Fin 83 := Fin.castLEEmb (by decide)

private def rankedTierRootTag : StackMachineTag (Option Bool) RankedTierSymbol RankedTierRoot.Λ RankedTierLabel
    RankedTierRoot.σ RankedTierRegister where
  writeSymbol := rankedTierWire
  readSymbol := rankedTierRead
  writeLabel := .root
  writeRegister state := (none,state,RankedTierHistory.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rankedTierHistoryTag : StackMachineTag SteinerOriginalRankedHistorySymbol RankedTierSymbol RankedTierHistory.Λ
    RankedTierLabel RankedTierHistory.σ RankedTierRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeLabel := .history
  writeRegister state := (none,RankedTierRoot.initialState,state)
  readRegister := fun r => r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private instance : DecidableEq RankedTierSymbol := @instDecidableEqSum _ _ inferInstance
  (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ instDecidableEqSteinerForestWeightedStartupSymbol
    (inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))))))

private def rankedTierSave : StackPrefixMove (Fin 83) RankedTierSymbol RankedTierLabel RankedTierRegister where
  source := 45
  destination := 81
  apart := by decide
  delimiter := some rankedTierBoundary
  insert := []
  again := .save
  after := some .feed
  initial := rankedTierInitial
  record := rankedTierRegister
  read := Prod.fst
  read_record _ := rfl

private def rankedTierFeed : StackPrefixMove (Fin 83) RankedTierSymbol RankedTierLabel RankedTierRegister where
  source := 81
  destination := 82
  apart := by decide
  delimiter := none
  insert := []
  again := .feed
  after := some (.root RankedTierRoot.main)
  initial := rankedTierInitial
  record := rankedTierRegister
  read := Prod.fst
  read_record _ := rfl

private def rankedTierInstall : RankedTierCode :=
  pop 6 (fun _ => rankedTierRegister) <|
    pop 6 (fun r _ => r) <|
      pop 45 (fun r _ => r) <|
        push 45 (fun r => r.1.getD (rankedTierWire (some false))) <|
          load (fun _ => rankedTierInitial) (goto fun _ => .history RankedTierHistory.main)

private def rankedTierProgram : RankedTierLabel → RankedTierCode
  | .save => rankedTierSave.code
  | .feed => rankedTierFeed.code
  | .root label => StackIndexEmbedding.statement rankedTierRootSlots
      (rankedTierRootTag.returningStatement .install (RankedTierRoot.m label))
  | .install => rankedTierInstall
  | .history label => StackIndexEmbedding.statement rankedTierHistorySlots
      (rankedTierHistoryTag.returningStatement .finish (RankedTierHistory.m label))
  | .finish => halt

/-- Evaluate the binary root draw and install its verdict before the exact original-tier program. -/
abbrev steinerUnaryForestRankedTierMachine : FinTM2 where
  K := Fin 83
  k₀ := 45
  k₁ := 22
  Γ _ := RankedTierSymbol
  Λ := RankedTierLabel
  σ := RankedTierRegister
  m := rankedTierProgram
  main := .save
  initialState := rankedTierInitial

private def rankedTierTapes (fields : List (Fin 83 × List RankedTierSymbol)) : Fin 83 → List RankedTierSymbol :=
  fields.foldr (fun field prior => Function.update prior field.1 field.2) (fun _ => [])

private def rankedTierCfg (label : Option RankedTierLabel) (tapes : Fin 83 → List RankedTierSymbol) :
    steinerUnaryForestRankedTierMachine.Cfg := ⟨label,rankedTierInitial,tapes⟩

private abbrev RankedTierRun (a b : steinerUnaryForestRankedTierMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestRankedTierMachine.step a (some b) clock

private def rankedTierOne {a b : steinerUnaryForestRankedTierMachine.Cfg}
    (transition : steinerUnaryForestRankedTierMachine.step a = some b) : RankedTierRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩

private def rankedTierThen {a b c : steinerUnaryForestRankedTierMachine.Cfg} {time next : ℕ}
    (first : RankedTierRun a b time) (second : RankedTierRun b c next) : RankedTierRun a c (time+next) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def rankedTierPrepare (root : List (Option Bool)) (history : List RankedTierSymbol) :
    let packet := root.map rankedTierWire
    RankedTierRun (rankedTierCfg (some .save) (rankedTierTapes [(45,packet++rankedTierBoundary::history)]))
      (rankedTierCfg (some (.root RankedTierRoot.main)) (rankedTierTapes [(45,history),(82,packet)]))
      (2*packet.length+2) := by
  let packet := root.map rankedTierWire
  let before := rankedTierTapes [(45,packet++rankedTierBoundary::history)]
  let saved := rankedTierTapes [(45,history),(81,packet.reverse)]
  let ready := rankedTierTapes [(45,history),(82,packet)]
  have allowed (letter : RankedTierSymbol) (present : letter ∈ packet) : rankedTierSave.accept (some letter) = true := by
    obtain ⟨word,_,rfl⟩ := List.mem_map.mp present
    simp [StackPrefixMove.accept,rankedTierSave,rankedTierBoundary,rankedTierWire]
  have stop : rankedTierSave.accept (rankedTierBoundary::history).head? = false := by
    simp [StackPrefixMove.accept,rankedTierSave]
  have save := rankedTierSave.run (host := rankedTierProgram) rfl packet (rankedTierBoundary::history) before rfl allowed stop
  have savedShape : rankedTierSave.afterTapes packet (rankedTierBoundary::history) before = saved := by
    change Function.update (Function.update before (81 : Fin 83) ([]++packet.reverse++before 81)) 45 history = _
    have vacant : before 81 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    funext port
    fin_cases port <;> rfl
  rw [savedShape] at save
  have feedShape : rankedTierFeed.afterTapes packet.reverse [] saved = ready := by
    change Function.update (Function.update saved (82 : Fin 83) ([]++packet.reverse.reverse++saved 82)) 81 [] = _
    have vacant : saved 82 = [] := rfl
    rw [vacant,List.nil_append,List.reverse_reverse,List.append_nil]
    funext port
    fin_cases port <;> rfl
  have feed := rankedTierFeed.runAll (host := rankedTierProgram) rfl packet.reverse saved rfl rfl
  rw [feedShape,List.length_reverse] at feed
  have run := rankedTierThen save feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change packet.length+1+(packet.length+1) ≤ 2*packet.length+2
  omega

private noncomputable def rankedTierRootRun (tier : ℕ) (draw : List Bool) (history : List RankedTierSymbol) :
    let raw := encodeSteinerUnaryForestHistoryBitStep (steinerForestRootDrawStep tier draw)
    let accepted := decide (binaryWordValue draw < 2^tier)
    RankedTierRun
      (rankedTierCfg (some (.root RankedTierRoot.main)) (rankedTierTapes [(45,history),(82,raw.map rankedTierWire)]))
      (rankedTierCfg (some .install) (rankedTierTapes [(6,[rankedTierWire (some accepted),rankedTierWire (some true)]),(45,history)]))
      (9*raw.length+10) := by
  let input := steinerForestRootDrawStep tier draw
  let raw := encodeSteinerUnaryForestHistoryBitStep input
  let reply := steinerUnaryForestHistoryBitStepAnswer input
  let passive := rankedTierTapes [(45,history)]
  have vacant (port : Fin 10) : passive (rankedTierRootSlots port) = [] := by
    fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton rankedTierRootSlots rankedTierRootTag
    .install passive vacant (initList RankedTierRoot raw) 0 raw (.root RankedTierRoot.main)
    rankedTierInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton rankedTierRootSlots rankedTierRootTag
    .install passive vacant (haltList RankedTierRoot reply) 6 reply .install
    rankedTierInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run rankedTierRootSlots rankedTierRootTag .install passive
    (base := RankedTierRoot.m) (host := rankedTierProgram) (fun _ => rfl) (steinerUnaryForestHistoryBitStepMachine_run input)
  rw [first,last] at run
  have before : Function.update passive (rankedTierRootSlots (0 : Fin 10)) (raw.map rankedTierRootTag.writeSymbol) =
      rankedTierTapes [(45,history),(82,raw.map rankedTierWire)] := by
    funext port
    fin_cases port <;> rfl
  have after : Function.update passive (rankedTierRootSlots (6 : Fin 10)) (reply.map rankedTierRootTag.writeSymbol) =
      rankedTierTapes [(6,reply.map rankedTierWire),(45,history)] := rfl
  rw [before,after] at run
  change RankedTierRun
    (rankedTierCfg (some (.root RankedTierRoot.main)) (rankedTierTapes [(45,history),(82,raw.map rankedTierWire)]))
    (rankedTierCfg (some .install) (rankedTierTapes [(6,reply.map rankedTierWire),(45,history)])) _ at run
  have exactReply : reply = [some (decide (binaryWordValue draw < 2^tier)),some true] :=
    steinerForestRootDrawStep_answer tier draw
  rw [exactReply] at run
  exact run

private def rankedTierInstallRun (history : List RankedTierSymbol) (accepted : Bool) :
    RankedTierRun
      (rankedTierCfg (some .install)
        (rankedTierTapes [(6,[rankedTierWire (some accepted),rankedTierWire (some true)]),(45,rankedTierWire (some true)::history)]))
      (rankedTierCfg (some (.history RankedTierHistory.main)) (rankedTierTapes [(45,rankedTierWire (some accepted)::history)])) 1 := by
  apply rankedTierOne
  change some (TM2.stepAux (rankedTierProgram .install) rankedTierInitial _) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some (RankedTierLabel.history RankedTierHistory.main)) rankedTierInitial)
  funext port
  fin_cases port <;> rfl

private def rankedTierOriginalInput {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerForestRankedTierInput) (accepted : Bool) : List SteinerOriginalRankedHistorySymbol :=
  encodeSteinerUnaryForestOriginalRankedHistory h graph arrivals (rankedTierHistory input accepted)

private theorem rankedTierOriginalInput_parts {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerForestRankedTierInput) (accepted : Bool) :
    (rankedTierOriginalInput h graph arrivals input accepted).map Sum.inr =
      rankedTierWire (some accepted)::((rankedTierOriginalInput h graph arrivals input true).map Sum.inr).tail := rfl

private noncomputable def rankedTierHistoryRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerForestRankedTierInput) :
    let accepted := decide (binaryWordValue input.rootDraw < 2^input.tier)
    let raw := rankedTierOriginalInput h graph arrivals input accepted
    let result := steinerUnaryForestRankedTierAnswer h graph arrivals input
    RankedTierRun (rankedTierCfg (some (.history RankedTierHistory.main)) (rankedTierTapes [(45,raw.map Sum.inr)]))
      (rankedTierCfg (some .finish) (rankedTierTapes [(22,result)]))
      ((steinerUnaryForestOriginalRankedHistoryClock h).eval raw.length) := by
  let accepted := decide (binaryWordValue input.rootDraw < 2^input.tier)
  let raw := rankedTierOriginalInput h graph arrivals input accepted
  let reply := steinerUnaryForestOriginalRankedHistoryAnswer h graph arrivals (rankedTierHistory input accepted)
  let passive : Fin 83 → List RankedTierSymbol := fun _ => []
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton rankedTierHistorySlots rankedTierHistoryTag
    .finish passive (fun _ => rfl) (initList RankedTierHistory raw) 45 raw (.history RankedTierHistory.main)
    rankedTierInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton rankedTierHistorySlots rankedTierHistoryTag
    .finish passive (fun _ => rfl) (haltList RankedTierHistory reply) 22 reply .finish
    rankedTierInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime RankedTierHistory raw (some reply) ((steinerUnaryForestOriginalRankedHistoryClock h).eval raw.length) :=
    steinerUnaryForestOriginalRankedHistoryMachine_run h graph arrivals (rankedTierHistory input accepted)
  have run := StackIndexEmbedding.mountedReturn_run rankedTierHistorySlots rankedTierHistoryTag .finish passive
    (base := RankedTierHistory.m) (host := rankedTierProgram) (fun _ => rfl) child
  rw [first,last] at run
  exact run

private def rankedTierFinish (output : List RankedTierSymbol) :
    RankedTierRun (rankedTierCfg (some .finish) (rankedTierTapes [(22,output)]))
      (haltList steinerUnaryForestRankedTierMachine output) 1 := by
  apply rankedTierOne
  change some (TM2.stepAux (rankedTierProgram .finish) rankedTierInitial _) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk none rankedTierInitial)
  funext port
  by_cases live : port = 22
  · subst port
    rfl
  · simp [rankedTierTapes,Function.update_of_ne,live]

private theorem rankedTierPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small big order
  change p.eval small ≤ p.eval big
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

private theorem rankedTierOriginalInput_length {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerForestRankedTierInput) (accepted : Bool) :
    (rankedTierOriginalInput h graph arrivals input accepted).length =
      (rankedTierOriginalInput h graph arrivals input true).length := by
  have left := congrArg List.length (rankedTierOriginalInput_parts h graph arrivals input accepted)
  have right := congrArg List.length (rankedTierOriginalInput_parts h graph arrivals input true)
  simp only [List.length_map,List.length_cons] at left right
  exact left.trans right.symm

private theorem rankedTierInput_length {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerForestRankedTierInput) :
    (encodeSteinerUnaryForestRankedTier h graph arrivals input).length =
      (encodeSteinerUnaryForestHistoryBitStep (steinerForestRootDrawStep input.tier input.rootDraw)).length+1+
        (rankedTierOriginalInput h graph arrivals input true).length := by
  simp only [encodeSteinerUnaryForestRankedTier,List.length_append,List.length_cons,List.length_map,rankedTierOriginalInput]
  omega

/-- Root activation preserves the fixed-height polynomial output frame. -/
theorem steinerUnaryForestRankedTierAnswer_length_le {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerForestRankedTierInput) :
    (steinerUnaryForestRankedTierAnswer h graph arrivals input).length ≤
      (steinerUnaryForestOriginalRankedHistoryFrame h).eval (encodeSteinerUnaryForestRankedTier h graph arrivals input).length := by
  let accepted := decide (binaryWordValue input.rootDraw < 2^input.tier)
  rw [steinerUnaryForestRankedTierAnswer,List.length_map]
  have length := rankedTierInput_length h graph arrivals input
  have unchanged := rankedTierOriginalInput_length h graph arrivals input accepted
  have fits : (rankedTierOriginalInput h graph arrivals input accepted).length ≤
      (encodeSteinerUnaryForestRankedTier h graph arrivals input).length := by omega
  exact (steinerUnaryForestOriginalRankedHistoryAnswer_length_le h graph arrivals (rankedTierHistory input accepted)).trans
    (rankedTierPolyMono _ fits)

/-- The binary root test adds only a linear term to the original history clock. -/
noncomputable def steinerUnaryForestRankedTierClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalRankedHistoryClock h+Polynomial.C 11*Polynomial.X+Polynomial.C 14

/-- Execute the root activation and complete ranked tier leg from the original trace. -/
noncomputable def steinerUnaryForestRankedTierMachine_run {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerForestRankedTierInput) :
    let word := encodeSteinerUnaryForestRankedTier h graph arrivals input
    TM2OutputsInTime steinerUnaryForestRankedTierMachine word (some (steinerUnaryForestRankedTierAnswer h graph arrivals input))
      ((steinerUnaryForestRankedTierClock h).eval word.length) := by
  let word := encodeSteinerUnaryForestRankedTier h graph arrivals input
  let root := encodeSteinerUnaryForestHistoryBitStep (steinerForestRootDrawStep input.tier input.rootDraw)
  let accepted := decide (binaryWordValue input.rootDraw < 2^input.tier)
  let inactive := (rankedTierOriginalInput h graph arrivals input true).map (Sum.inr (α := Unit))
  let live := rankedTierOriginalInput h graph arrivals input accepted
  let output := steinerUnaryForestRankedTierAnswer h graph arrivals input
  have inputShape : word = root.map rankedTierWire++rankedTierBoundary::inactive := rfl
  have defaultFlag : inactive = rankedTierWire (some true)::inactive.tail := rankedTierOriginalInput_parts h graph arrivals input true
  have testedFlag : live.map (Sum.inr (α := Unit)) = rankedTierWire (some accepted)::inactive.tail :=
    rankedTierOriginalInput_parts h graph arrivals input accepted
  have prepare := rankedTierPrepare root inactive
  have test := rankedTierRootRun input.tier input.rootDraw inactive
  have install := rankedTierInstallRun inactive.tail accepted
  have history := rankedTierHistoryRun h graph arrivals input
  change RankedTierRun
    (rankedTierCfg (some .install)
      (rankedTierTapes [(6,[rankedTierWire (some accepted),rankedTierWire (some true)]),(45,rankedTierWire (some true)::inactive.tail)]))
    (rankedTierCfg (some (.history RankedTierHistory.main))
      (rankedTierTapes [(45,rankedTierWire (some accepted)::inactive.tail)])) _ at install
  rw [← defaultFlag,← testedFlag] at install
  have finish := rankedTierFinish output
  have run := rankedTierThen (rankedTierThen (rankedTierThen (rankedTierThen prepare test) install) history) finish
  have initial : initList steinerUnaryForestRankedTierMachine word =
      rankedTierCfg (some .save) (rankedTierTapes [(45,word)]) := by
    apply congrArg (TM2.Cfg.mk (some RankedTierLabel.save) rankedTierInitial)
    funext port
    by_cases live : port = 45
    · subst port
      rfl
    · simp [rankedTierTapes,Function.update_of_ne,live]
  change EvalsToInTime _ (initList steinerUnaryForestRankedTierMachine word) (some (haltList _ output)) _
  rw [initial,inputShape]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  let X := word.length
  have shape : X = root.length+1+(rankedTierOriginalInput h graph arrivals input true).length :=
    rankedTierInput_length h graph arrivals input
  have unchanged : live.length = (rankedTierOriginalInput h graph arrivals input true).length :=
    rankedTierOriginalInput_length h graph arrivals input accepted
  have fits : live.length ≤ X := by omega
  have bound : (steinerUnaryForestOriginalRankedHistoryClock h).eval live.length ≤
      (steinerUnaryForestOriginalRankedHistoryClock h).eval X := rankedTierPolyMono _ fits
  change 2*(root.map rankedTierWire).length+2+(9*root.length+10)+1+
    (steinerUnaryForestOriginalRankedHistoryClock h).eval live.length+1 ≤ (steinerUnaryForestRankedTierClock h).eval X
  simp only [List.length_map,steinerUnaryForestRankedTierClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

noncomputable def steinerUnaryForestRankedTierMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × SteinerForestRankedTierInput =>
        encodeSteinerUnaryForestRankedTier h input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryForestRankedTierAnswer h input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryForestRankedTierMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestRankedTierClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryForestRankedTierMachine_run h input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
