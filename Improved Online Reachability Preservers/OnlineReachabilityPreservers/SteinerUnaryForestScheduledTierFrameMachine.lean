import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalTierFromPacketMachine
import OnlineReachabilityPreservers.SteinerUnaryForestRoundingJobLegMachine

/-! Frame the next scheduled tier while retaining the decoded leg and remaining jobs. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : Fintype SteinerForestRoundingJobLegSymbol := (steinerUnaryForestRoundingJobLegMachine 0).Γk₀Fin
private instance : Fintype SteinerForestOriginalTierPacketSymbol := steinerUnaryForestOriginalTierPacketMachine.Γk₀Fin

/-- The immutable tier-word portions and a decoded leg with its continuation, if present. -/
structure SteinerForestScheduledTierFrameInput where
  head : List SteinerForestOriginalRankedTierSymbol
  tail : List SteinerForestOriginalRankedTierSymbol
  next : Option (List SteinerSeedLowCellLookupSymbol × List SteinerForestRoundingJobLegSymbol)
  deriving DecidableEq

/-- Tier packet words and job-stream words retain disjoint tags. -/
abbrev SteinerForestScheduledTierFrameSymbol := Unit ⊕ (SteinerForestOriginalTierPacketSymbol ⊕ SteinerForestRoundingJobLegSymbol)

private abbrev ScheduledTierFrameSymbol := SteinerForestScheduledTierFrameSymbol
private def scheduledTierBoundary : ScheduledTierFrameSymbol := Sum.inl ()
private def scheduledTierPacketWire (item : SteinerForestOriginalTierPacketSymbol) : ScheduledTierFrameSymbol := Sum.inr (Sum.inl item)
private def scheduledTierJobWire (item : SteinerForestRoundingJobLegSymbol) : ScheduledTierFrameSymbol := Sum.inr (Sum.inr item)
private def scheduledTierPacketField : ScheduledTierFrameSymbol := scheduledTierPacketWire (Sum.inl ())
private def scheduledTierWorker (item : SteinerForestOriginalRankedTierSymbol) : ScheduledTierFrameSymbol :=
  scheduledTierPacketWire (Sum.inr (Sum.inl item))
private def scheduledTierCoordinate (item : SteinerSeedLowCellLookupSymbol) : ScheduledTierFrameSymbol :=
  scheduledTierPacketWire (Sum.inr (Sum.inr item))
private def scheduledTierJobCoordinate (item : SteinerSeedLowCellLookupSymbol) : ScheduledTierFrameSymbol :=
  scheduledTierJobWire (Sum.inr (Sum.inr item))
private def scheduledTierJobFound : ScheduledTierFrameSymbol := scheduledTierJobWire (Sum.inl true)
private def scheduledTierJobStop : ScheduledTierFrameSymbol := scheduledTierJobWire (Sum.inl false)

private def scheduledTierJobReply : Option (List SteinerSeedLowCellLookupSymbol × List SteinerForestRoundingJobLegSymbol) → List ScheduledTierFrameSymbol
  | none => [scheduledTierJobStop]
  | some (leg,later) => scheduledTierJobFound::(leg.map scheduledTierJobCoordinate++scheduledTierJobStop::later.map scheduledTierJobWire)

/-- The fixed input fields precede the exact reply from the next-job decoder. -/
def encodeSteinerForestScheduledTierFrame (input : SteinerForestScheduledTierFrameInput) : List SteinerForestScheduledTierFrameSymbol :=
  input.head.map scheduledTierWorker++scheduledTierBoundary::(input.tail.map scheduledTierWorker++scheduledTierBoundary::scheduledTierJobReply input.next)

/-- A ready tier packet precedes the intact job reply. An empty schedule gives the finished marker. -/
def steinerUnaryForestScheduledTierFrameAnswer (input : SteinerForestScheduledTierFrameInput) : List SteinerForestScheduledTierFrameSymbol :=
  match input.next with
  | none => [scheduledTierJobStop]
  | some (leg,later) =>
    let packet := encodeSteinerForestOriginalTierPacket ⟨input.head,leg,input.tail⟩
    packet.map scheduledTierPacketWire++scheduledTierBoundary::scheduledTierJobReply (some (leg,later))

/-- The original graph, arrivals and fair tape provide the same fixed input for each leg. -/
def steinerForestScheduledTierFrameInputOfStream (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (stream : SteinerForestRoundingJobStream) : SteinerForestScheduledTierFrameInput :=
  ⟨steinerForestOriginalTierPacketHead h graph arrivals,steinerForestOriginalTierPacketTail graph tape,
    match stream.jobs with
    | [] => none
    | job::rest => some (steinerUnaryForestRoundingLegAnswer h ⟨stream.vertices,job.trial,job.tier,job.rank⟩,
        encodeSteinerForestRoundingJobStream ⟨stream.vertices,rest⟩)⟩

/-- The third field is exactly the actual native job decoder's output under its tag. -/
theorem encodeSteinerForestScheduledTierFrame_ofStream (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (stream : SteinerForestRoundingJobStream) :
    encodeSteinerForestScheduledTierFrame (steinerForestScheduledTierFrameInputOfStream h graph arrivals tape stream) =
      (steinerForestOriginalTierPacketHead h graph arrivals).map scheduledTierWorker++scheduledTierBoundary::
        ((steinerForestOriginalTierPacketTail graph tape).map scheduledTierWorker++scheduledTierBoundary::
          (steinerForestRoundingJobLegAnswer h stream).map scheduledTierJobWire) := by
  obtain ⟨vertices,jobs⟩ := stream
  cases jobs with
  | nil => rfl
  | cons job rest =>
    simp only [encodeSteinerForestScheduledTierFrame,steinerForestScheduledTierFrameInputOfStream,scheduledTierJobReply,
      steinerForestRoundingJobLegAnswer,List.map_cons,List.map_append,List.map_map]
    rfl

/-- At an original job the ready frame is exactly the worker input and the original decoded reply. -/
theorem steinerUnaryForestScheduledTierFrameAnswer_original (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob) :
    let vertex := (steinerForestOriginalRoundingJobData h graph.toFinset job member).2.2
    let coords : SteinerForestSeedLegCoordinates := ⟨job.trial,(heightForestRoot vertex).val,job.tier,heightForestSide vertex,
      (heightForestHistory vertex).val.map Fin.val⟩
    let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
    steinerUnaryForestScheduledTierFrameAnswer (steinerForestScheduledTierFrameInputOfStream h graph arrivals tape stream) =
      (encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape coords).map scheduledTierPacketWire++scheduledTierBoundary::
        (steinerForestRoundingJobLegAnswer h stream).map scheduledTierJobWire := by
  intro vertex coords stream
  have leg : steinerUnaryForestRoundingLegAnswer h ⟨n,job.trial,job.tier,job.rank⟩ = encodeSteinerForestSeedLegCoordinates coords :=
    steinerForestRoundingJob_coordinates job member
  change (encodeSteinerForestOriginalTierPacket ⟨steinerForestOriginalTierPacketHead h graph arrivals,
      steinerUnaryForestRoundingLegAnswer h ⟨n,job.trial,job.tier,job.rank⟩,steinerForestOriginalTierPacketTail graph tape⟩).map scheduledTierPacketWire++
      scheduledTierBoundary::scheduledTierJobReply (some (steinerUnaryForestRoundingLegAnswer h ⟨n,job.trial,job.tier,job.rank⟩,
        encodeSteinerForestRoundingJobStream ⟨n,rest⟩)) = _
  rw [leg,steinerForestRoundingJobLegAnswer_original h graph.toFinset job member rest]
  simp only [scheduledTierJobReply,List.map_cons,List.map_append,List.map_map]
  rfl

private inductive ScheduledTierFrameMove where
  | saveHead | saveTail | restoreTail | restoreReply | restoreCoordinates | restoreHead | savePacket | emitPacket
  deriving DecidableEq

private instance : Fintype ScheduledTierFrameMove where
  elems := {.saveHead,.saveTail,.restoreTail,.restoreReply,.restoreCoordinates,.restoreHead,.savePacket,.emitPacket}
  complete part := by cases part <;> decide

private inductive ScheduledTierFrameLabel where
  | move (phase : ScheduledTierFrameMove) | status | coordinates | separate | clearHead | clearTail
  deriving Fintype

private abbrev ScheduledTierFrameRegister := Option ScheduledTierFrameSymbol
private abbrev ScheduledTierFrameCode := StackMachineTag.Program (Fin 7) ScheduledTierFrameSymbol ScheduledTierFrameLabel ScheduledTierFrameRegister

private def scheduledTierMove (source destination : Fin 7) (apart : source ≠ destination) (delimiter : Option ScheduledTierFrameSymbol)
    (insert : List ScheduledTierFrameSymbol) (part : ScheduledTierFrameMove) (next : Option ScheduledTierFrameLabel) :
    StackPrefixMove (Fin 7) ScheduledTierFrameSymbol ScheduledTierFrameLabel ScheduledTierFrameRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move part
  after := next
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def scheduledTierTransfer : ScheduledTierFrameMove → StackPrefixMove (Fin 7) ScheduledTierFrameSymbol ScheduledTierFrameLabel ScheduledTierFrameRegister
  | .saveHead => scheduledTierMove 0 1 (by decide) (some scheduledTierBoundary) [] .saveHead (some (.move .saveTail))
  | .saveTail => scheduledTierMove 0 2 (by decide) (some scheduledTierBoundary) [] .saveTail (some .status)
  | .restoreTail => scheduledTierMove 2 3 (by decide) none [scheduledTierPacketField] .restoreTail (some .coordinates)
  | .restoreReply => scheduledTierMove 5 0 (by decide) none [scheduledTierJobFound] .restoreReply (some (.move .restoreCoordinates))
  | .restoreCoordinates => scheduledTierMove 4 3 (by decide) none [scheduledTierPacketField] .restoreCoordinates (some (.move .restoreHead))
  | .restoreHead => scheduledTierMove 1 3 (by decide) none [] .restoreHead (some .separate)
  | .savePacket => scheduledTierMove 3 6 (by decide) none [] .savePacket (some (.move .emitPacket))
  | .emitPacket => scheduledTierMove 6 0 (by decide) none [] .emitPacket none

private def scheduledTierReadCoordinate : ScheduledTierFrameSymbol → Option SteinerSeedLowCellLookupSymbol
  | .inr (.inr (.inr (.inr coord))) => some coord
  | _ => none

private def scheduledTierSeen (register : ScheduledTierFrameRegister) : Option SteinerSeedLowCellLookupSymbol := register.bind scheduledTierReadCoordinate
private def scheduledTierNext (label : ScheduledTierFrameLabel) : ScheduledTierFrameCode := load (fun _ => none) (goto fun _ => label)
private def scheduledTierPut (port : Fin 7) (token : ScheduledTierFrameSymbol) (rest : ScheduledTierFrameCode) : ScheduledTierFrameCode := push port (fun _ => token) rest
private def scheduledTierPop (port : Fin 7) (rest : ScheduledTierFrameCode) : ScheduledTierFrameCode := pop port (fun _ seen => seen) rest

private def scheduledTierProgram : ScheduledTierFrameLabel → ScheduledTierFrameCode
  | .move part => (scheduledTierTransfer part).code
  | .status => scheduledTierPop 0 <| branch (fun r => decide (r = some scheduledTierJobFound))
      (scheduledTierNext (.move .restoreTail)) (scheduledTierNext .clearHead)
  | .coordinates => scheduledTierPop 0 <| branch (fun r => (scheduledTierSeen r).isSome)
      (push 4 (fun r => scheduledTierCoordinate ((scheduledTierSeen r).getD default))
        (push 5 (fun r => scheduledTierJobCoordinate ((scheduledTierSeen r).getD default)) (scheduledTierNext .coordinates)))
      (scheduledTierPut 0 scheduledTierJobStop (scheduledTierNext (.move .restoreReply)))
  | .separate => scheduledTierPut 0 scheduledTierBoundary (scheduledTierNext (.move .savePacket))
  | .clearHead => scheduledTierPop 1 <| branch Option.isSome (scheduledTierNext .clearHead) (scheduledTierNext .clearTail)
  | .clearTail => scheduledTierPop 2 <| branch Option.isSome (scheduledTierNext .clearTail)
      (scheduledTierPut 0 scheduledTierJobStop (load (fun _ => none) halt))

/-- Native framing preserves the whole continuation and distinguishes a finished stream. -/
abbrev steinerUnaryForestScheduledTierFrameMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 0
  Γ _ := ScheduledTierFrameSymbol
  Λ := ScheduledTierFrameLabel
  σ := ScheduledTierFrameRegister
  m := scheduledTierProgram
  initialState := none
  main := .move .saveHead

private abbrev ScheduledTierFrameHost := steinerUnaryForestScheduledTierFrameMachine

private def scheduledTierTapes (input head tail packet coords reply transfer : List ScheduledTierFrameSymbol) : Fin 7 → List ScheduledTierFrameSymbol :=
  ![input,head,tail,packet,coords,reply,transfer]

private def scheduledTierCfg (label : Option ScheduledTierFrameLabel) (input head tail packet coords reply transfer : List ScheduledTierFrameSymbol) :
    ScheduledTierFrameHost.Cfg := ⟨label,none,scheduledTierTapes input head tail packet coords reply transfer⟩

private abbrev ScheduledTierRun (a b : ScheduledTierFrameHost.Cfg) (time : ℕ) := EvalsToInTime ScheduledTierFrameHost.step a (some b) time

private def scheduledTierThen {a b c : ScheduledTierFrameHost.Cfg} {x y : ℕ}
    (first : ScheduledTierRun a b x) (second : ScheduledTierRun b c y) : ScheduledTierRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def scheduledTierTick (label : ScheduledTierFrameLabel) (tapes : Fin 7 → List ScheduledTierFrameSymbol) (after : ScheduledTierFrameHost.Cfg)
    (step : TM2.stepAux (scheduledTierProgram label) none tapes = after) : ScheduledTierRun ⟨some label,none,tapes⟩ after 1 :=
  ⟨⟨1,congrArg some step⟩,le_rfl⟩

private def scheduledTierMoveFixed (phase : ScheduledTierFrameMove) (symbols : List SteinerForestOriginalRankedTierSymbol) (rest : List ScheduledTierFrameSymbol)
    (a b : Fin 7 → List ScheduledTierFrameSymbol) (delimiter : (scheduledTierTransfer phase).delimiter = some scheduledTierBoundary)
    (source : a (scheduledTierTransfer phase).source = symbols.map scheduledTierWorker++scheduledTierBoundary::rest)
    (output : (scheduledTierTransfer phase).afterTapes (symbols.map scheduledTierWorker) (scheduledTierBoundary::rest) a = b) :
    ScheduledTierRun ⟨some (.move phase),none,a⟩ ⟨(scheduledTierTransfer phase).after,none,b⟩ (symbols.length+1) := by
  let part := scheduledTierTransfer phase
  let word := symbols.map scheduledTierWorker
  have active : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = none := by cases phase <;> rfl
  have code : scheduledTierProgram part.again = part.code := by rw [active]; rfl
  have allowed (symbol : ScheduledTierFrameSymbol) (member : symbol ∈ word) : part.accept (some symbol) = true := by
    obtain ⟨raw,_,rfl⟩ := List.mem_map.mp member
    simp [StackPrefixMove.accept,show part.delimiter = _ from delimiter,scheduledTierWorker,scheduledTierPacketWire,scheduledTierBoundary]
  have stop : part.accept (scheduledTierBoundary::rest).head? = false := by
    simp [StackPrefixMove.accept,show part.delimiter = _ from delimiter]
  have run := part.run (host := scheduledTierProgram) code word (scheduledTierBoundary::rest) a source allowed stop
  rw [active,initial,show part.afterTapes _ _ _ = _ from output,show word.length = symbols.length from List.length_map scheduledTierWorker] at run
  exact run

private def scheduledTierMoveWhole (phase : ScheduledTierFrameMove) (word : List ScheduledTierFrameSymbol) (a b : Fin 7 → List ScheduledTierFrameSymbol)
    (delimiter : (scheduledTierTransfer phase).delimiter = none) (source : a (scheduledTierTransfer phase).source = word)
    (output : (scheduledTierTransfer phase).afterTapes word [] a = b) :
    ScheduledTierRun ⟨some (.move phase),none,a⟩ ⟨(scheduledTierTransfer phase).after,none,b⟩ (word.length+1) := by
  let part := scheduledTierTransfer phase
  have active : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = none := by cases phase <;> rfl
  have code : scheduledTierProgram part.again = part.code := by rw [active]; rfl
  have run := part.runAll (host := scheduledTierProgram) code word a source delimiter
  rw [active,initial,show part.afterTapes _ _ _ = _ from output] at run
  exact run

private def scheduledTierSaveFixed (head tail : List SteinerForestOriginalRankedTierSymbol) (reply : List ScheduledTierFrameSymbol) :
    let a := head.map scheduledTierWorker
    let b := tail.map scheduledTierWorker
    ScheduledTierRun (scheduledTierCfg (some (.move .saveHead)) (a++scheduledTierBoundary::(b++scheduledTierBoundary::reply)) [] [] [] [] [] [])
      (scheduledTierCfg (some .status) reply a.reverse b.reverse [] [] [] []) (head.length+tail.length+2) := by
  let a := head.map scheduledTierWorker
  let b := tail.map scheduledTierWorker
  let afterHead := scheduledTierTapes (b++scheduledTierBoundary::reply) a.reverse [] [] [] [] []
  let before := scheduledTierTapes (a++scheduledTierBoundary::(b++scheduledTierBoundary::reply)) [] [] [] [] [] []
  let afterTail := scheduledTierTapes reply a.reverse b.reverse [] [] [] []
  have saveHead := scheduledTierMoveFixed .saveHead head (b++scheduledTierBoundary::reply) before afterHead rfl rfl (by
    change Function.update (Function.update before 1 ([]++a.reverse++[])) 0 (b++scheduledTierBoundary::reply) = _
    simp only [List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl)
  have saveTail := scheduledTierMoveFixed .saveTail tail reply afterHead afterTail rfl rfl (by
    change Function.update (Function.update afterHead 2 ([]++b.reverse++[])) 0 reply = _
    simp only [List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl)
  have run := scheduledTierThen saveHead saveTail
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def scheduledTierDuplicateLeg (coords : List SteinerSeedLowCellLookupSymbol)
    (later head packet gathered saved : List ScheduledTierFrameSymbol) :
    ScheduledTierRun (scheduledTierCfg (some .coordinates) (coords.map scheduledTierJobCoordinate++scheduledTierJobStop::later) head [] packet gathered saved [])
      (scheduledTierCfg (some (.move .restoreReply)) (scheduledTierJobStop::later) head [] packet
        ((coords.map scheduledTierCoordinate).reverse++gathered) ((coords.map scheduledTierJobCoordinate).reverse++saved) []) (coords.length+1) := by
  induction coords generalizing gathered saved with
  | nil =>
    refine scheduledTierTick .coordinates _ _ ?_
    apply congrArg (TM2.Cfg.mk (some (ScheduledTierFrameLabel.move .restoreReply)) none)
    funext slot
    fin_cases slot <;> rfl
  | cons token rest ih =>
    let remaining := rest.map scheduledTierJobCoordinate++scheduledTierJobStop::later
    let first := scheduledTierCoordinate token
    let second := scheduledTierJobCoordinate token
    have tick : ScheduledTierRun (scheduledTierCfg (some .coordinates) (second::remaining) head [] packet gathered saved [])
        (scheduledTierCfg (some .coordinates) remaining head [] packet (first::gathered) (second::saved) []) 1 := by
      refine scheduledTierTick .coordinates _ _ ?_
      apply congrArg (TM2.Cfg.mk (some ScheduledTierFrameLabel.coordinates) none)
      funext slot
      fin_cases slot <;> rfl
    have run := scheduledTierThen tick (ih (first::gathered) (second::saved))
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def scheduledTierClearHeadRun (head tail : List ScheduledTierFrameSymbol) :
    ScheduledTierRun (scheduledTierCfg (some .clearHead) [] head tail [] [] [] [])
      (scheduledTierCfg (some .clearTail) [] [] tail [] [] [] []) (head.length+1) := by
  induction head with
  | nil =>
    refine scheduledTierTick .clearHead _ _ ?_
    apply congrArg (TM2.Cfg.mk (some ScheduledTierFrameLabel.clearTail) none)
    funext slot
    fin_cases slot <;> rfl
  | cons token rest ih =>
    have tick : ScheduledTierRun (scheduledTierCfg (some .clearHead) [] (token::rest) tail [] [] [] [])
        (scheduledTierCfg (some .clearHead) [] rest tail [] [] [] []) 1 := by
      refine scheduledTierTick .clearHead _ _ ?_
      apply congrArg (TM2.Cfg.mk (some ScheduledTierFrameLabel.clearHead) none)
      funext slot
      fin_cases slot <;> rfl
    have run := scheduledTierThen tick ih
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by simp only [List.length_cons]; omega)⟩

private def scheduledTierClearTailRun (tail : List ScheduledTierFrameSymbol) :
    ScheduledTierRun (scheduledTierCfg (some .clearTail) [] [] tail [] [] [] [])
      (scheduledTierCfg none [scheduledTierJobStop] [] [] [] [] [] []) (tail.length+1) := by
  induction tail with
  | nil =>
    refine scheduledTierTick .clearTail _ _ ?_
    apply congrArg (TM2.Cfg.mk none none)
    funext slot
    fin_cases slot <;> rfl
  | cons token rest ih =>
    have tick : ScheduledTierRun (scheduledTierCfg (some .clearTail) [] [] (token::rest) [] [] [] [])
        (scheduledTierCfg (some .clearTail) [] [] rest [] [] [] []) 1 := by
      refine scheduledTierTick .clearTail _ _ ?_
      apply congrArg (TM2.Cfg.mk (some ScheduledTierFrameLabel.clearTail) none)
      funext slot
      fin_cases slot <;> rfl
    have run := scheduledTierThen tick ih
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by simp only [List.length_cons]; omega)⟩

private def scheduledTierEnd (head tail : List ScheduledTierFrameSymbol) :
    ScheduledTierRun (scheduledTierCfg (some .status) [scheduledTierJobStop] head tail [] [] [] [])
      (scheduledTierCfg none [scheduledTierJobStop] [] [] [] [] [] []) (head.length+tail.length+3) := by
  have tick : ScheduledTierRun (scheduledTierCfg (some .status) [scheduledTierJobStop] head tail [] [] [] [])
      (scheduledTierCfg (some .clearHead) [] head tail [] [] [] []) 1 := by
    refine scheduledTierTick .status _ _ ?_
    apply congrArg (TM2.Cfg.mk (some ScheduledTierFrameLabel.clearHead) none)
    funext slot
    fin_cases slot <;> rfl
  have run := scheduledTierThen (scheduledTierThen tick (scheduledTierClearHeadRun head tail)) (scheduledTierClearTailRun tail)
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def scheduledTierReady (head tail : List SteinerForestOriginalRankedTierSymbol) (leg : List SteinerSeedLowCellLookupSymbol)
    (later : List SteinerForestRoundingJobLegSymbol) :
    let a := head.map scheduledTierWorker
    let b := tail.map scheduledTierWorker
    let reply := scheduledTierJobReply (some (leg,later))
    let packet := (encodeSteinerForestOriginalTierPacket ⟨head,leg,tail⟩).map scheduledTierPacketWire
    ScheduledTierRun (scheduledTierCfg (some .status) reply a.reverse b.reverse [] [] [] [])
      (scheduledTierCfg none (packet++scheduledTierBoundary::reply) [] [] [] [] [] [])
      (head.length+tail.length+3*leg.length+2*packet.length+9) := by
  let a := head.map scheduledTierWorker
  let b := tail.map scheduledTierWorker
  let l := leg.map scheduledTierJobCoordinate
  let c := leg.map scheduledTierCoordinate
  let rest := later.map scheduledTierJobWire
  let reply := scheduledTierJobReply (some (leg,later))
  let packet := (encodeSteinerForestOriginalTierPacket ⟨head,leg,tail⟩).map scheduledTierPacketWire
  let afterStatus := scheduledTierTapes (l++scheduledTierJobStop::rest) a.reverse b.reverse [] [] [] []
  let tailField := scheduledTierPacketField::b
  let afterRestoreTail := scheduledTierTapes (l++scheduledTierJobStop::rest) a.reverse [] tailField [] [] []
  let afterDuplicate := scheduledTierTapes (scheduledTierJobStop::rest) a.reverse [] tailField c.reverse l.reverse []
  let afterReply := scheduledTierTapes reply a.reverse [] tailField c.reverse [] []
  let coordsPlaced := scheduledTierPacketField::(c++tailField)
  let afterCoords := scheduledTierTapes reply a.reverse [] coordsPlaced [] [] []
  let afterHead := scheduledTierTapes reply [] [] packet [] [] []
  let afterSeparation := scheduledTierTapes (scheduledTierBoundary::reply) [] [] packet [] [] []
  let saved := scheduledTierTapes (scheduledTierBoundary::reply) [] [] [] [] [] packet.reverse
  have found : ScheduledTierRun (scheduledTierCfg (some .status) reply a.reverse b.reverse [] [] [] [])
      ⟨some (.move .restoreTail),none,afterStatus⟩ 1 := by
    refine scheduledTierTick .status _ _ ?_
    apply congrArg (TM2.Cfg.mk (some (ScheduledTierFrameLabel.move .restoreTail)) none)
    funext slot
    fin_cases slot <;> rfl
  have restoreTail := scheduledTierMoveWhole .restoreTail b.reverse afterStatus afterRestoreTail rfl rfl (by
    change Function.update (Function.update afterStatus 3 ([scheduledTierPacketField]++b.reverse.reverse++[])) 2 [] = _
    simp only [List.singleton_append,List.append_nil,List.reverse_reverse]
    funext slot
    fin_cases slot <;> rfl)
  have copy := scheduledTierDuplicateLeg leg rest a.reverse tailField [] []
  simp only [List.append_nil] at copy
  have restoreReply := scheduledTierMoveWhole .restoreReply l.reverse afterDuplicate afterReply rfl rfl (by
    change Function.update (Function.update afterDuplicate 0 ([scheduledTierJobFound]++l.reverse.reverse++scheduledTierJobStop::rest)) 5 [] = _
    simp only [List.singleton_append,List.reverse_reverse]
    funext slot
    fin_cases slot <;> rfl)
  have restoreCoords := scheduledTierMoveWhole .restoreCoordinates c.reverse afterReply afterCoords rfl rfl (by
    change Function.update (Function.update afterReply 3 ([scheduledTierPacketField]++c.reverse.reverse++tailField)) 4 [] = _
    simp only [List.singleton_append,List.reverse_reverse]
    funext slot
    fin_cases slot <;> rfl)
  have frame : a++coordsPlaced = packet := by
    simp only [packet,encodeSteinerForestOriginalTierPacket,List.map_append,List.map_map,List.map_cons]
    rfl
  have restoreHead := scheduledTierMoveWhole .restoreHead a.reverse afterCoords afterHead rfl rfl (by
    change Function.update (Function.update afterCoords 3 ([]++a.reverse.reverse++coordsPlaced)) 1 [] = _
    simp only [List.nil_append,List.reverse_reverse,frame]
    funext slot
    fin_cases slot <;> rfl)
  have separate : ScheduledTierRun ⟨some .separate,none,afterHead⟩ ⟨some (.move .savePacket),none,afterSeparation⟩ 1 := by
    refine scheduledTierTick .separate _ _ ?_
    apply congrArg (TM2.Cfg.mk (some (ScheduledTierFrameLabel.move .savePacket)) none)
    funext slot
    fin_cases slot <;> rfl
  have save := scheduledTierMoveWhole .savePacket packet afterSeparation saved rfl rfl (by
    change Function.update (Function.update afterSeparation 6 ([]++packet.reverse++[])) 3 [] = _
    simp only [List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl)
  have emit := scheduledTierMoveWhole .emitPacket packet.reverse saved (scheduledTierTapes (packet++scheduledTierBoundary::reply) [] [] [] [] [] []) rfl rfl (by
    change Function.update (Function.update saved 0 ([]++packet.reverse.reverse++scheduledTierBoundary::reply)) 6 [] = _
    simp only [List.nil_append,List.reverse_reverse]
    funext slot
    fin_cases slot <;> rfl)
  have clipped := scheduledTierThen (scheduledTierThen (scheduledTierThen found restoreTail) copy) restoreReply
  have prepared := scheduledTierThen (scheduledTierThen clipped restoreCoords) restoreHead
  have run := scheduledTierThen (scheduledTierThen (scheduledTierThen prepared separate) save) emit
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(b.reverse.length+1)+(leg.length+1)+(l.reverse.length+1)+(c.reverse.length+1)+(a.reverse.length+1)+1+
    (packet.length+1)+(packet.reverse.length+1) ≤ head.length+tail.length+3*leg.length+2*packet.length+9
  simp only [a,b,l,c,List.length_reverse,List.length_map]
  omega

private theorem scheduledTierPacketSize (head : List SteinerForestOriginalRankedTierSymbol) (leg : List SteinerSeedLowCellLookupSymbol)
    (tail : List SteinerForestOriginalRankedTierSymbol) :
    (encodeSteinerForestOriginalTierPacket ⟨head,leg,tail⟩).length = head.length+leg.length+tail.length+2 := by
  simp only [encodeSteinerForestOriginalTierPacket,List.length_append,List.length_cons,List.length_map]
  omega

private def scheduledTierFrameRun (input : SteinerForestScheduledTierFrameInput) :
    let raw := encodeSteinerForestScheduledTierFrame input
    ScheduledTierRun (scheduledTierCfg (some (.move .saveHead)) raw [] [] [] [] [] [])
      (scheduledTierCfg none (steinerUnaryForestScheduledTierFrameAnswer input) [] [] [] [] [] []) (5*raw.length) := by
  obtain ⟨head,tail,outcome⟩ := input
  cases outcome with
  | none =>
    let raw := encodeSteinerForestScheduledTierFrame ⟨head,tail,none⟩
    have prepared := scheduledTierSaveFixed head tail [scheduledTierJobStop]
    have closed := scheduledTierEnd (head.map scheduledTierWorker).reverse (tail.map scheduledTierWorker).reverse
    have run := scheduledTierThen prepared closed
    have size : raw.length = head.length+tail.length+3 := by
      simp only [raw,encodeSteinerForestScheduledTierFrame,scheduledTierJobReply,List.length_append,List.length_cons,List.length_map,List.length_nil]
      omega
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change head.length+tail.length+2+((head.map scheduledTierWorker).reverse.length+(tail.map scheduledTierWorker).reverse.length+3) ≤ 5*raw.length
    simp only [List.length_reverse,List.length_map]
    omega
  | some words =>
    obtain ⟨leg,later⟩ := words
    let raw := encodeSteinerForestScheduledTierFrame ⟨head,tail,some (leg,later)⟩
    let reply := scheduledTierJobReply (some (leg,later))
    let packet := (encodeSteinerForestOriginalTierPacket ⟨head,leg,tail⟩).map scheduledTierPacketWire
    have prepared := scheduledTierSaveFixed head tail reply
    have ready := scheduledTierReady head tail leg later
    have run := scheduledTierThen prepared ready
    have size : raw.length = head.length+tail.length+leg.length+later.length+4 := by
      simp only [raw,encodeSteinerForestScheduledTierFrame,scheduledTierJobReply,List.length_append,List.length_cons,List.length_map]
      omega
    have packetSize : packet.length = head.length+leg.length+tail.length+2 := by
      rw [show packet.length = (encodeSteinerForestOriginalTierPacket ⟨head,leg,tail⟩).length from List.length_map _]
      exact scheduledTierPacketSize head leg tail
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change head.length+tail.length+2+(head.length+tail.length+3*leg.length+2*packet.length+9) ≤ 5*raw.length
    omega

/-- Produce the worker packet while retaining the exact original job reply in linear time. -/
def steinerUnaryForestScheduledTierFrameMachine_run (input : SteinerForestScheduledTierFrameInput) :
    let raw := encodeSteinerForestScheduledTierFrame input
    TM2OutputsInTime steinerUnaryForestScheduledTierFrameMachine raw (some (steinerUnaryForestScheduledTierFrameAnswer input)) (5*raw.length) := by
  let raw := encodeSteinerForestScheduledTierFrame input
  let out := steinerUnaryForestScheduledTierFrameAnswer input
  have run := scheduledTierFrameRun input
  have start : scheduledTierCfg (some (.move .saveHead)) raw [] [] [] [] [] [] = initList ScheduledTierFrameHost raw := by
    apply congrArg (TM2.Cfg.mk (some (ScheduledTierFrameLabel.move .saveHead)) none)
    funext slot
    fin_cases slot <;> rfl
  have finish : scheduledTierCfg none out [] [] [] [] [] [] = haltList ScheduledTierFrameHost out := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot
    fin_cases slot <;> rfl
  change ScheduledTierRun (scheduledTierCfg (some (.move .saveHead)) raw [] [] [] [] [] [])
    (scheduledTierCfg none out [] [] [] [] [] []) _ at run
  rw [start,finish] at run
  exact run

noncomputable def steinerUnaryForestScheduledTierFrameMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerForestScheduledTierFrame id steinerUnaryForestScheduledTierFrameAnswer where
  tm := steinerUnaryForestScheduledTierFrameMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 5*Polynomial.X
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_C_mul,Polynomial.eval_X] using steinerUnaryForestScheduledTierFrameMachine_run input

/-- Including the untouched continuation and the ready packet increases size by at most a factor of two. -/
theorem steinerUnaryForestScheduledTierFrameAnswer_length_le (input : SteinerForestScheduledTierFrameInput) :
    (steinerUnaryForestScheduledTierFrameAnswer input).length ≤ 2*(encodeSteinerForestScheduledTierFrame input).length := by
  obtain ⟨head,tail,outcome⟩ := input
  cases outcome with
  | none =>
    simp only [steinerUnaryForestScheduledTierFrameAnswer,encodeSteinerForestScheduledTierFrame,scheduledTierJobReply,
      List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega
  | some words =>
    obtain ⟨leg,later⟩ := words
    simp only [steinerUnaryForestScheduledTierFrameAnswer,encodeSteinerForestScheduledTierFrame,scheduledTierJobReply,
      List.length_append,List.length_map,List.length_cons,scheduledTierPacketSize]
    omega

end OnlineReachabilityPreservers
