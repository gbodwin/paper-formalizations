import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestRankedTierFrameMachine

/-! Execute the assembled tier input on the original trace and retain the later seed fields. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev JoinedTierSymbol := SteinerForestRankedTierFrameSymbol

private def joinedTierDivider : JoinedTierSymbol := Sum.inl ()
private def joinedTierWire (symbol : SteinerForestRankedTierSymbol) : JoinedTierSymbol := Sum.inr (Sum.inl symbol)
private def joinedTierRead : JoinedTierSymbol → Option SteinerForestRankedTierSymbol
  | Sum.inr (Sum.inl symbol) => some symbol
  | _ => none

private def joinedTierSeed (symbol : SteinerGraphSeedStartSymbol) : JoinedTierSymbol :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr symbol))))))
private def joinedTierSuffix (suffix : List SteinerGraphSeedStartSymbol) : List JoinedTierSymbol :=
  joinedTierSeed steinerGraphSeedEarlyDivider::suffix.map joinedTierSeed

/-- Supply the next history scan with full capacity for its tier and the exact joined requests. -/
def steinerForestRankedTierJoinedInput (width tier : ℕ) (input : SteinerForestRankedDrawJoinInput) : SteinerForestRankedTierInput :=
  ⟨width,tier,tier+1,input.root,steinerForestRankedDrawRequests input.pairs input.draws⟩

/-- The worker's verdict and capacity code precede the original retained seed fields. -/
def steinerUnaryForestRankedTierJoinedAnswer (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (input : SteinerForestRankedDrawJoinInput) : List SteinerForestRankedTierFrameSymbol :=
  (steinerUnaryForestRankedTierAnswer h graph arrivals (steinerForestRankedTierJoinedInput width tier input)).map joinedTierWire++
    joinedTierDivider::joinedTierSuffix input.suffix

/-- The same address and draw streams from original seed cells always form a valid joined packet. -/
def steinerForestRankedDrawJoinInputOfCells {n : ℕ} (h : ℕ) (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) (cells : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol) :
    SteinerForestRankedDrawJoinInput :=
  let positions := steinerForestTierSeedPositions h G trial root tier side node
  let words := steinerSeedLowCellLookupWords cells positions
  let pairs := steinerForestCopiedRankPairs (steinerForestCopyRankOffset n h root.val side) side
    (steinerHistoryPrefixRanks n h (node.val.map Fin.val))
  ⟨pairs,words.headD [],words.tail,suffix,
    steinerForestRankedDrawJoin_balanced root side node words (by
      simp only [words,steinerSeedLowCellLookupWords,List.length_map,positions,steinerForestTierSeedPositions_length])⟩

/-- Installing the joined data gives exactly the same root and history draws as the source lookup. -/
theorem steinerForestRankedTierJoinedInput_cells {n : ℕ} (h : ℕ) (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale G h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) (cells : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol) :
    steinerForestRankedTierJoinedInput ((forestScale G h).log2+1) tier.val
      (steinerForestRankedDrawJoinInputOfCells h G trial root tier side node cells suffix) =
      steinerForestRankedTierInputFromCells h G trial root tier side node cells := by
  rw [← steinerForestRankedTierInputFromLookups_eq h G trial root tier side node cells]
  let words := steinerSeedLowCellLookupWords cells (steinerForestTierSeedPositions h G trial root tier side node)
  change (⟨(forestScale G h).log2+1,tier.val,tier.val+1,words.headD [],
    steinerForestRankedDrawRequests
      (steinerForestCopiedRankPairs (steinerForestCopyRankOffset n h root.val side) side
        (steinerHistoryPrefixRanks n h (node.val.map Fin.val))) words.tail⟩ : SteinerForestRankedTierInput) = _
  rw [steinerForestRankedDrawRequests_original (h := h) G root tier side node words]
  rfl

/-- The joined tier result on the original decoded cells is the exact typed tier verdict and code. -/
theorem steinerUnaryForestRankedTierJoinedAnswer_decoded {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) (bits : List Bool) (suffix : List SteinerGraphSeedStartSymbol) :
    let G := graph.toFinset
    let coordinates := finSteinerEarlyCoordinateIndexWithWordWork G h ((forestScale G h).log2+1) rfl
    (steinerGraphSeedFieldsOfTape h graph bits).map (fun fields =>
      steinerUnaryForestRankedTierJoinedAnswer h graph arrivals ((forestScale G h).log2+1) tier.val
        (steinerForestRankedDrawJoinInputOfCells h G trial root tier side node (fields.1.map steinerSeedValueWord) suffix)) =
    (decodeCompleteSteinerSeed G h coordinates (finSteinerVertexIndex n) (steinerArcIndex G) bits).map (fun decoded =>
      (steinerUnaryForestRankedTierAnswer h graph arrivals
        (steinerForestRankedTierInput h graph root side node tier (decoded.1.1 trial root tier))).map joinedTierWire++
        joinedTierDivider::joinedTierSuffix suffix) := by
  intro G coordinates
  let keep (word : List SteinerForestRankedTierSymbol) := word.map joinedTierWire++joinedTierDivider::joinedTierSuffix suffix
  have effective := congrArg (Option.map keep)
    (steinerUnaryForestRankedTierAnswer_decodedCells h graph arrivals trial root tier side node bits)
  have kept (cells : List (List Bool)) :
      (steinerForestRankedDrawJoinInputOfCells h G trial root tier side node cells suffix).suffix = suffix := rfl
  simp only [Option.map_map,Function.comp_def,keep] at effective
  simpa only [steinerUnaryForestRankedTierJoinedAnswer,steinerForestRankedTierJoinedInput_cells,kept,G,coordinates] using effective

private abbrev JoinedTierFrame := steinerUnaryForestRankedTierFrameMachine
private abbrev JoinedTierWorker := steinerUnaryForestRankedTierMachine
private instance : Fintype JoinedTierFrame.Λ := JoinedTierFrame.ΛFin
private instance : Fintype JoinedTierFrame.σ := JoinedTierFrame.σFin
private instance : Fintype JoinedTierWorker.Λ := JoinedTierWorker.ΛFin
private instance : Fintype JoinedTierWorker.σ := JoinedTierWorker.σFin

private inductive JoinedTierMove where
  | saveWorker | saveSuffix | feedWorker | feedSuffix | saveVerdict | emitVerdict
  deriving DecidableEq

private instance : Fintype JoinedTierMove where
  elems := {.saveWorker,.saveSuffix,.feedWorker,.feedSuffix,.saveVerdict,.emitVerdict}
  complete phase := by cases phase <;> decide

private inductive JoinedTierLabel where
  | move (phase : JoinedTierMove) | frame (label : JoinedTierFrame.Λ) | worker (label : JoinedTierWorker.Λ)
  deriving Fintype

private abbrev JoinedTierRegister := Option JoinedTierSymbol × JoinedTierFrame.σ × JoinedTierWorker.σ
private abbrev JoinedTierCode := StackMachineTag.Program (Fin 85) JoinedTierSymbol JoinedTierLabel JoinedTierRegister

private def joinedTierRegister (seen : Option JoinedTierSymbol) : JoinedTierRegister :=
  (seen,JoinedTierFrame.initialState,JoinedTierWorker.initialState)
private def joinedTierInitial := joinedTierRegister none
private def joinedTierFrameLabel : JoinedTierLabel := .frame JoinedTierFrame.main
private def joinedTierWorkerLabel : JoinedTierLabel := .worker JoinedTierWorker.main

private def joinedTierFrameSlots : Fin 7 ↪ Fin 85 := Fin.castLEEmb (by decide)
private def joinedTierWorkerSlots : Fin 83 ↪ Fin 85 := Fin.castLEEmb (by decide)

private def joinedTierFrameTag : StackMachineTag JoinedTierSymbol JoinedTierSymbol JoinedTierFrame.Λ JoinedTierLabel
    JoinedTierFrame.σ JoinedTierRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .frame
  writeRegister r := (none,r,JoinedTierWorker.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def joinedTierWorkerTag : StackMachineTag SteinerForestRankedTierSymbol JoinedTierSymbol JoinedTierWorker.Λ JoinedTierLabel
    JoinedTierWorker.σ JoinedTierRegister where
  writeSymbol := joinedTierWire
  readSymbol := joinedTierRead
  writeLabel := .worker
  writeRegister r := (none,JoinedTierFrame.initialState,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def joinedTierTransfer (source destination : Fin 85) (apart : source ≠ destination)
    (delimiter : Option JoinedTierSymbol) (insert : List JoinedTierSymbol) (phase : JoinedTierMove) (after : Option JoinedTierLabel) :
    StackPrefixMove (Fin 85) JoinedTierSymbol JoinedTierLabel JoinedTierRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := after
  initial := joinedTierInitial
  record := joinedTierRegister
  read := Prod.fst
  read_record _ := rfl

private def joinedTierMove : JoinedTierMove → StackPrefixMove (Fin 85) JoinedTierSymbol JoinedTierLabel JoinedTierRegister
  | .saveWorker => joinedTierTransfer 0 83 (by decide) (some joinedTierDivider) [] .saveWorker (some (.move .saveSuffix))
  | .saveSuffix => joinedTierTransfer 0 84 (by decide) none [] .saveSuffix (some (.move .feedWorker))
  | .feedWorker => joinedTierTransfer 83 45 (by decide) none [] .feedWorker (some joinedTierWorkerLabel)
  | .feedSuffix => joinedTierTransfer 84 0 (by decide) none [joinedTierDivider] .feedSuffix (some (.move .saveVerdict))
  | .saveVerdict => joinedTierTransfer 22 83 (by decide) none [] .saveVerdict (some (.move .emitVerdict))
  | .emitVerdict => joinedTierTransfer 83 0 (by decide) none [] .emitVerdict none

private def joinedTierProgram : JoinedTierLabel → JoinedTierCode
  | .move phase => (joinedTierMove phase).code
  | .frame label => StackIndexEmbedding.statement joinedTierFrameSlots
      (joinedTierFrameTag.returningStatement (.move .saveWorker) (JoinedTierFrame.m label))
  | .worker label => StackIndexEmbedding.statement joinedTierWorkerSlots
      (joinedTierWorkerTag.returningStatement (.move .feedSuffix) (JoinedTierWorker.m label))

/-- Run both the original tier framer and the ranked worker on their exact live tapes. -/
abbrev steinerUnaryForestRankedTierJoinedMachine : FinTM2 where
  K := Fin 85
  k₀ := 0
  k₁ := 0
  Γ _ := JoinedTierSymbol
  Λ := JoinedTierLabel
  σ := JoinedTierRegister
  m := joinedTierProgram
  main := joinedTierFrameLabel
  initialState := joinedTierInitial

private def joinedTierTapes (fields : List (Fin 85 × List JoinedTierSymbol)) : Fin 85 → List JoinedTierSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def joinedTierCfg (label : Option JoinedTierLabel) (fields : List (Fin 85 × List JoinedTierSymbol)) :
    steinerUnaryForestRankedTierJoinedMachine.Cfg := ⟨label,joinedTierInitial,joinedTierTapes fields⟩

private abbrev JoinedTierRun (a b : steinerUnaryForestRankedTierJoinedMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestRankedTierJoinedMachine.step a (some b) time

private def joinedTierThen {a b c : steinerUnaryForestRankedTierJoinedMachine.Cfg} {x y : ℕ} (first : JoinedTierRun a b x)
    (last : JoinedTierRun b c y) : JoinedTierRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def joinedTierMoveAll (phase : JoinedTierMove) (word : List JoinedTierSymbol)
    (before after : List (Fin 85 × List JoinedTierSymbol)) (delimiter : (joinedTierMove phase).delimiter = none)
    (input : joinedTierTapes before (joinedTierMove phase).source = word)
    (output : (joinedTierMove phase).afterTapes word [] (joinedTierTapes before) = joinedTierTapes after)
    (label : (joinedTierMove phase).again = .move phase) (init : (joinedTierMove phase).initial = joinedTierInitial) :
    JoinedTierRun (joinedTierCfg (some (.move phase)) before) (joinedTierCfg (joinedTierMove phase).after after) (word.length+1) := by
  let part := joinedTierMove phase
  have start : joinedTierProgram part.again = part.code := by rw [show part.again = _ from label]; rfl
  have run := part.runAll (host := joinedTierProgram) start word (joinedTierTapes before) input delimiter
  rw [show part.afterTapes _ _ _ = _ from output,show part.again = _ from label,show part.initial = _ from init] at run
  exact run

private noncomputable def joinedTierRunFramer (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (input : SteinerForestRankedDrawJoinInput) :
    let raw := encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier input
    let framed := steinerUnaryForestRankedTierFrameAnswer h graph arrivals width tier input
    JoinedTierRun (joinedTierCfg (some joinedTierFrameLabel) [(0,raw)]) (joinedTierCfg (some (.move .saveWorker)) [(0,framed)])
      (steinerUnaryForestRankedTierFrameClock.eval raw.length) := by
  let raw := encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier input
  let framed := steinerUnaryForestRankedTierFrameAnswer h graph arrivals width tier input
  let empty := joinedTierTapes []
  let returned := JoinedTierLabel.move .saveWorker
  have entered := StackIndexEmbedding.mountedReturn_singleton joinedTierFrameSlots joinedTierFrameTag returned empty
    (fun _ => rfl) rfl (initList JoinedTierFrame raw) 0 raw joinedTierFrameLabel joinedTierInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_singleton joinedTierFrameSlots joinedTierFrameTag returned empty
    (fun _ => rfl) rfl (haltList JoinedTierFrame framed) 0 framed returned joinedTierInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run joinedTierFrameSlots joinedTierFrameTag returned empty
    (base := JoinedTierFrame.m) (host := joinedTierProgram) (fun _ => rfl)
    (steinerUnaryForestRankedTierFrameMachine_run h graph arrivals width tier input)
  rw [entered,left] at run
  exact run

private def joinedTierPrepare (worker suffix : List JoinedTierSymbol) (clean : joinedTierDivider ∉ worker) :
    JoinedTierRun (joinedTierCfg (some (.move .saveWorker)) [(0,worker++joinedTierDivider::suffix)])
      (joinedTierCfg (some joinedTierWorkerLabel) [(45,worker),(84,suffix.reverse)]) (2*worker.length+suffix.length+3) := by
  let first : List (Fin 85 × List JoinedTierSymbol) := [(0,worker++joinedTierDivider::suffix)]
  let saved : List (Fin 85 × List JoinedTierSymbol) := [(0,suffix),(83,worker.reverse)]
  let staged : List (Fin 85 × List JoinedTierSymbol) := [(83,worker.reverse),(84,suffix.reverse)]
  let ready : List (Fin 85 × List JoinedTierSymbol) := [(45,worker),(84,suffix.reverse)]
  let part := joinedTierMove .saveWorker
  have accept (a : JoinedTierSymbol) (seen : a ∈ worker) : part.accept (some a) = true := by
    have different : a ≠ joinedTierDivider := fun same => clean (same ▸ seen)
    simp [part,joinedTierMove,joinedTierTransfer,StackPrefixMove.accept,different]
  have moved := part.run (host := joinedTierProgram) rfl worker (joinedTierDivider::suffix) (joinedTierTapes first) rfl accept rfl
  have after : part.afterTapes worker (joinedTierDivider::suffix) (joinedTierTapes first) = joinedTierTapes saved := by
    change Function.update (Function.update (joinedTierTapes first) 83 ([]++worker.reverse++[])) 0 suffix = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl
  rw [after] at moved
  have movedSuffix := joinedTierMoveAll .saveSuffix suffix saved staged rfl rfl (by
    change Function.update (Function.update (joinedTierTapes saved) 84 ([]++suffix.reverse++[])) 0 [] = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have feed := joinedTierMoveAll .feedWorker worker.reverse staged ready rfl rfl (by
    change Function.update (Function.update (joinedTierTapes staged) 45 ([]++worker.reverse.reverse++[])) 83 [] = _
    rw [List.nil_append,List.reverse_reverse,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := joinedTierThen (joinedTierThen moved movedSuffix) feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse]
  omega

private noncomputable def joinedTierRunWorker (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (input : SteinerForestRankedTierInput) (suffix : List JoinedTierSymbol) :
    let raw := encodeSteinerUnaryForestRankedTier h graph arrivals input
    let out := steinerUnaryForestRankedTierAnswer h graph arrivals input
    JoinedTierRun (joinedTierCfg (some joinedTierWorkerLabel) [(45,raw.map joinedTierWire),(84,suffix.reverse)])
      (joinedTierCfg (some (.move .feedSuffix)) [(22,out.map joinedTierWire),(84,suffix.reverse)])
      ((steinerUnaryForestRankedTierClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestRankedTier h graph arrivals input
  let out := steinerUnaryForestRankedTierAnswer h graph arrivals input
  let passive := joinedTierTapes [(84,suffix.reverse)]
  let returned := JoinedTierLabel.move .feedSuffix
  have spare (slot : Fin 83) : passive (joinedTierWorkerSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton joinedTierWorkerSlots joinedTierWorkerTag returned passive spare
    (initList JoinedTierWorker raw) 45 raw joinedTierWorkerLabel joinedTierInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton joinedTierWorkerSlots joinedTierWorkerTag returned passive spare
    (haltList JoinedTierWorker out) 22 out returned joinedTierInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run joinedTierWorkerSlots joinedTierWorkerTag returned passive
    (base := JoinedTierWorker.m) (host := joinedTierProgram) (fun _ => rfl)
    (steinerUnaryForestRankedTierMachine_run h graph arrivals input)
  rw [entered,left] at run
  exact run

private def joinedTierFinish (verdict suffix : List JoinedTierSymbol) :
    JoinedTierRun (joinedTierCfg (some (.move .feedSuffix)) [(22,verdict),(84,suffix.reverse)])
      (joinedTierCfg none [(0,verdict++joinedTierDivider::suffix)]) (suffix.length+2*verdict.length+3) := by
  let first : List (Fin 85 × List JoinedTierSymbol) := [(22,verdict),(84,suffix.reverse)]
  let suffixReady : List (Fin 85 × List JoinedTierSymbol) := [(0,joinedTierDivider::suffix),(22,verdict)]
  let saved : List (Fin 85 × List JoinedTierSymbol) := [(0,joinedTierDivider::suffix),(83,verdict.reverse)]
  let ready : List (Fin 85 × List JoinedTierSymbol) := [(0,verdict++joinedTierDivider::suffix)]
  have putSuffix := joinedTierMoveAll .feedSuffix suffix.reverse first suffixReady rfl rfl (by
    change Function.update (Function.update (joinedTierTapes first) 0 ([joinedTierDivider]++suffix.reverse.reverse++[])) 84 [] = _
    rw [List.reverse_reverse,List.append_nil,List.singleton_append]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have getVerdict := joinedTierMoveAll .saveVerdict verdict suffixReady saved rfl rfl (by
    change Function.update (Function.update (joinedTierTapes suffixReady) 83 ([]++verdict.reverse++[])) 22 [] = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have putVerdict := joinedTierMoveAll .emitVerdict verdict.reverse saved ready rfl rfl (by
    change Function.update (Function.update (joinedTierTapes saved) 0 ([]++verdict.reverse.reverse++joinedTierDivider::suffix)) 83 [] = _
    rw [List.nil_append,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := joinedTierThen (joinedTierThen putSuffix getVerdict) putVerdict
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse]
  omega

private theorem joinedTierFramed (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (input : SteinerForestRankedDrawJoinInput) :
    steinerUnaryForestRankedTierFrameAnswer h graph arrivals width tier input =
      (encodeSteinerUnaryForestRankedTier h graph arrivals (steinerForestRankedTierJoinedInput width tier input)).map joinedTierWire++
        joinedTierDivider::joinedTierSuffix input.suffix := rfl

private theorem joinedTierPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small large order
  change p.eval small ≤ p.eval large
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

/-- The available polynomial space covers the worker's projected result and the archived seed fields. -/
noncomputable def steinerUnaryForestRankedTierJoinedFrame (h : ℕ) : Polynomial ℕ :=
  (steinerUnaryForestOriginalRankedHistoryFrame h).comp steinerUnaryForestRankedTierAssemblyFrame+
    steinerUnaryForestRankedTierAssemblyFrame

private theorem joinedTierWorker_length_le (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (input : SteinerForestRankedDrawJoinInput) :
    (encodeSteinerUnaryForestRankedTier h graph arrivals (steinerForestRankedTierJoinedInput width tier input)).length+
        (joinedTierSuffix input.suffix).length+1 ≤
      steinerUnaryForestRankedTierAssemblyFrame.eval
        (encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier input).length := by
  have original := steinerUnaryForestRankedTierFrameAnswer_length_le h graph arrivals width tier input
  rw [joinedTierFramed] at original
  simp only [List.length_append,List.length_cons,List.length_map] at original
  omega

theorem steinerUnaryForestRankedTierJoinedAnswer_length_le (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (input : SteinerForestRankedDrawJoinInput) :
    (steinerUnaryForestRankedTierJoinedAnswer h graph arrivals width tier input).length ≤
      (steinerUnaryForestRankedTierJoinedFrame h).eval (encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier input).length := by
  let X := (encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier input).length
  let prepared := steinerForestRankedTierJoinedInput width tier input
  let worker := encodeSteinerUnaryForestRankedTier h graph arrivals prepared
  let verdict := steinerUnaryForestRankedTierAnswer h graph arrivals prepared
  let suffix := joinedTierSuffix input.suffix
  let frame := steinerUnaryForestRankedTierAssemblyFrame.eval X
  have space : worker.length+suffix.length+1 ≤ frame := joinedTierWorker_length_le h graph arrivals width tier input
  have workerFits : worker.length ≤ frame := by omega
  have suffixFits : suffix.length+1 ≤ frame := by omega
  have supported : verdict.length ≤ (steinerUnaryForestOriginalRankedHistoryFrame h).eval frame :=
    (steinerUnaryForestRankedTierAnswer_length_le h graph arrivals prepared).trans
      (joinedTierPolyMono (steinerUnaryForestOriginalRankedHistoryFrame h) workerFits)
  change (verdict.map joinedTierWire++joinedTierDivider::suffix).length ≤ (steinerUnaryForestRankedTierJoinedFrame h).eval X
  simp only [List.length_append,List.length_cons,List.length_map,steinerUnaryForestRankedTierJoinedFrame,Polynomial.eval_add,Polynomial.eval_comp]
  exact Nat.add_le_add supported suffixFits

/-- The clock pays for the exact frame, the original ranked tier worker, and both field transfers. -/
noncomputable def steinerUnaryForestRankedTierJoinedClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestRankedTierFrameClock+
    (steinerUnaryForestRankedTierClock h).comp steinerUnaryForestRankedTierAssemblyFrame+
    Polynomial.C 2*(steinerUnaryForestRankedTierJoinedFrame h)+Polynomial.C 6

/-- Construct the exact worker input, execute the ranked tier, and retain the complete seed suffix. -/
noncomputable def steinerUnaryForestRankedTierJoinedMachine_run (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (width tier : ℕ) (input : SteinerForestRankedDrawJoinInput) :
    let raw := encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier input
    TM2OutputsInTime steinerUnaryForestRankedTierJoinedMachine raw (some (steinerUnaryForestRankedTierJoinedAnswer h graph arrivals width tier input))
      ((steinerUnaryForestRankedTierJoinedClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier input
  let X := raw.length
  let prepared := steinerForestRankedTierJoinedInput width tier input
  let worker := encodeSteinerUnaryForestRankedTier h graph arrivals prepared
  let verdict := steinerUnaryForestRankedTierAnswer h graph arrivals prepared
  let suffix := joinedTierSuffix input.suffix
  let out := steinerUnaryForestRankedTierJoinedAnswer h graph arrivals width tier input
  have frame := joinedTierRunFramer h graph arrivals width tier input
  rw [joinedTierFramed] at frame
  have clean : joinedTierDivider ∉ worker.map joinedTierWire := by
    intro found
    obtain ⟨symbol,_,same⟩ := List.mem_map.mp found
    cases same
  have begin := joinedTierPrepare (worker.map joinedTierWire) suffix clean
  have solved := joinedTierRunWorker h graph arrivals prepared suffix
  have finish := joinedTierFinish (verdict.map joinedTierWire) suffix
  have run := joinedTierThen (joinedTierThen (joinedTierThen frame begin) solved) finish
  have initial : joinedTierCfg (some joinedTierFrameLabel) [(0,raw)] = initList steinerUnaryForestRankedTierJoinedMachine raw := by
    apply congrArg (TM2.Cfg.mk (some joinedTierFrameLabel) joinedTierInitial)
    funext slot; fin_cases slot <;> rfl
  have final : joinedTierCfg none [(0,out)] = haltList steinerUnaryForestRankedTierJoinedMachine out := by
    apply congrArg (TM2.Cfg.mk none joinedTierInitial)
    funext slot; fin_cases slot <;> rfl
  change JoinedTierRun (joinedTierCfg (some joinedTierFrameLabel) [(0,raw)]) (joinedTierCfg none [(0,out)]) _ at run
  rw [initial,final] at run
  have fits : worker.length+suffix.length+1 ≤ steinerUnaryForestRankedTierAssemblyFrame.eval X :=
    joinedTierWorker_length_le h graph arrivals width tier input
  have workerFits : worker.length ≤ steinerUnaryForestRankedTierAssemblyFrame.eval X := by omega
  have allowedTime : (steinerUnaryForestRankedTierClock h).eval worker.length ≤
      (steinerUnaryForestRankedTierClock h).eval (steinerUnaryForestRankedTierAssemblyFrame.eval X) :=
    joinedTierPolyMono _ workerFits
  have outFits : verdict.length ≤ (steinerUnaryForestOriginalRankedHistoryFrame h).eval (steinerUnaryForestRankedTierAssemblyFrame.eval X) :=
    (steinerUnaryForestRankedTierAnswer_length_le h graph arrivals prepared).trans
      (joinedTierPolyMono (steinerUnaryForestOriginalRankedHistoryFrame h) workerFits)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change steinerUnaryForestRankedTierFrameClock.eval X+(2*(worker.map joinedTierWire).length+suffix.length+3)+
    (steinerUnaryForestRankedTierClock h).eval worker.length+(suffix.length+2*(verdict.map joinedTierWire).length+3) ≤
      (steinerUnaryForestRankedTierJoinedClock h).eval X
  simp only [steinerUnaryForestRankedTierJoinedClock,steinerUnaryForestRankedTierJoinedFrame,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_C,List.length_map]
  omega

noncomputable def steinerUnaryForestRankedTierJoinedMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × (ℕ × ℕ) × SteinerForestRankedDrawJoinInput =>
        encodeSteinerUnaryForestRankedTierFrame h input.2.1 input.2.2.1 input.2.2.2.1.1 input.2.2.2.1.2 input.2.2.2.2)
      id (fun input => steinerUnaryForestRankedTierJoinedAnswer h input.2.1 input.2.2.1 input.2.2.2.1.1 input.2.2.2.1.2 input.2.2.2.2) where
  tm := steinerUnaryForestRankedTierJoinedMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestRankedTierJoinedClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryForestRankedTierJoinedMachine_run h input.2.1 input.2.2.1 input.2.2.2.1.1 input.2.2.2.1.2 input.2.2.2.2

end OnlineReachabilityPreservers
