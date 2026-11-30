import OnlineReachabilityPreservers.SteinerUnaryForestScheduledTierFrameMachine

/-! Execute one decoded scheduled tier while keeping its original continuation. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : Fintype SteinerForestScheduledTierFrameSymbol := steinerUnaryForestScheduledTierFrameMachine.Γk₀Fin

private abbrev ScheduledTierRunSymbol := SteinerForestScheduledTierFrameSymbol
private def scheduledTierRunBoundary : ScheduledTierRunSymbol := Sum.inl ()
private def scheduledTierRunWorkerWire (item : SteinerForestOriginalTierPacketSymbol) : ScheduledTierRunSymbol := Sum.inr (Sum.inl item)
private def scheduledTierRunJobWire (item : SteinerForestRoundingJobLegSymbol) : ScheduledTierRunSymbol := Sum.inr (Sum.inr item)
private def scheduledTierRunDone : ScheduledTierRunSymbol := scheduledTierRunJobWire (Sum.inl false)

/-- The scheduled worker receives the fixed encoded context and the actual decoded reply. -/
def encodeSteinerForestScheduledTierRun (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (stream : SteinerForestRoundingJobStream) : List SteinerForestScheduledTierFrameSymbol :=
  encodeSteinerForestScheduledTierFrame (steinerForestScheduledTierFrameInputOfStream h graph arrivals tape stream)

/-- A completed decision is followed by the preserved decoded leg and exact later jobs. -/
def steinerForestScheduledTierRunAnswer (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply) (stream : SteinerForestRoundingJobStream) :
    List SteinerForestScheduledTierFrameSymbol :=
  (steinerUnaryForestOriginalTierFromPacketAnswer h graph arrivals coords reply).map scheduledTierRunWorkerWire++
    scheduledTierRunBoundary::(steinerForestRoundingJobLegAnswer h stream).map scheduledTierRunJobWire

/-- The canonical tier coordinates for this original scheduled job. -/
def steinerForestScheduledTierCoordinates (h : ℕ) {n : ℕ} (G : Arcs (Fin n)) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h G) : SteinerForestSeedLegCoordinates :=
  let data := steinerForestOriginalRoundingJobData h G job member
  let vertex := data.2.2
  ⟨data.1.val,(heightForestRoot vertex).val,data.2.1.val,heightForestSide vertex,(heightForestHistory vertex).val.map Fin.val⟩

/-- The exact original finite-tape reply at the scheduled job. -/
noncomputable def steinerForestScheduledTierOriginalReply (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) : SteinerForestOriginalRankedDrawReply :=
  let data := steinerForestOriginalRoundingJobData h graph.toFinset job member
  let vertex := data.2.2
  steinerForestOriginalRankedDrawReply h graph tape data.1 (heightForestRoot vertex) data.2.1 (heightForestSide vertex) (heightForestHistory vertex)

private theorem scheduledTierRunValid (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) :
    SteinerForestOriginalRankedDrawCorrespondence h graph tape (steinerForestScheduledTierCoordinates h graph.toFinset job member)
      (steinerForestScheduledTierOriginalReply h graph tape job member) := by
  let data := steinerForestOriginalRoundingJobData h graph.toFinset job member
  let vertex := data.2.2
  exact (steinerForestOriginalRankedDrawCorrespondence_original h graph tape data.1 (heightForestRoot vertex) data.2.1
    (heightForestSide vertex) (heightForestHistory vertex)).choose_spec

private abbrev ScheduledTierRunFrame := steinerUnaryForestScheduledTierFrameMachine
private abbrev ScheduledTierRunWorker (h : ℕ) := steinerUnaryForestOriginalTierFromPacketMachine h
private abbrev ScheduledTierRunWorkerLabel := (ScheduledTierRunWorker 0).Λ
private abbrev ScheduledTierRunWorkerRegister := (ScheduledTierRunWorker 0).σ
private instance : Fintype ScheduledTierRunFrame.Λ := ScheduledTierRunFrame.ΛFin
private instance : Fintype ScheduledTierRunFrame.σ := ScheduledTierRunFrame.σFin
private instance : Fintype ScheduledTierRunWorkerLabel := (ScheduledTierRunWorker 0).ΛFin
private instance : Fintype ScheduledTierRunWorkerRegister := (ScheduledTierRunWorker 0).σFin

private inductive ScheduledTierRunMove where
  | savePacket | restorePacket | saveOutput | emitOutput
  deriving DecidableEq

private instance : Fintype ScheduledTierRunMove where
  elems := {.savePacket,.restorePacket,.saveOutput,.emitOutput}
  complete part := by cases part <;> decide

private inductive ScheduledTierRunLabel where
  | frame (label : ScheduledTierRunFrame.Λ) | worker (label : ScheduledTierRunWorkerLabel) | move (part : ScheduledTierRunMove) | inspect | separate
  deriving Fintype

private abbrev ScheduledTierRunRegister := Option ScheduledTierRunSymbol × ScheduledTierRunFrame.σ × ScheduledTierRunWorkerRegister
private abbrev ScheduledTierRunProgram := StackMachineTag.Program (Fin 90) ScheduledTierRunSymbol ScheduledTierRunLabel ScheduledTierRunRegister

private def scheduledTierRunRegister (seen : Option ScheduledTierRunSymbol) : ScheduledTierRunRegister :=
  (seen,ScheduledTierRunFrame.initialState,(ScheduledTierRunWorker 0).initialState)
private def scheduledTierRunInitial := scheduledTierRunRegister none
private def scheduledTierRunFrameEntry : ScheduledTierRunLabel := .frame ScheduledTierRunFrame.main
private def scheduledTierRunWorkerEntry : ScheduledTierRunLabel := .worker (ScheduledTierRunWorker 0).main
private def scheduledTierRunFrameSlots : Fin 7 ↪ Fin 90 := Fin.castLEEmb (by decide)
private def scheduledTierRunWorkerSlots : Fin 88 ↪ Fin 90 := (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 90) 88).toEmbedding

private def scheduledTierRunFrameTag : StackMachineTag ScheduledTierRunSymbol ScheduledTierRunSymbol ScheduledTierRunFrame.Λ
    ScheduledTierRunLabel ScheduledTierRunFrame.σ ScheduledTierRunRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,(ScheduledTierRunWorker 0).initialState)
  readRegister r := r.2.1
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def scheduledTierRunWorkerTag : StackMachineTag SteinerForestOriginalTierPacketSymbol ScheduledTierRunSymbol ScheduledTierRunWorkerLabel
    ScheduledTierRunLabel ScheduledTierRunWorkerRegister ScheduledTierRunRegister where
  writeSymbol := scheduledTierRunWorkerWire
  readSymbol
    | .inr (.inl token) => some token
    | _ => none
  writeRegister r := (none,ScheduledTierRunFrame.initialState,r)
  readRegister r := r.2.2
  writeLabel := .worker
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def scheduledTierRunMove (source destination : Fin 90) (apart : source ≠ destination) (delimiter : Option ScheduledTierRunSymbol)
    (part : ScheduledTierRunMove) (next : Option ScheduledTierRunLabel) :
    StackPrefixMove (Fin 90) ScheduledTierRunSymbol ScheduledTierRunLabel ScheduledTierRunRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := .move part
  after := next
  initial := scheduledTierRunInitial
  record := scheduledTierRunRegister
  read := Prod.fst
  read_record _ := rfl

private def scheduledTierRunTransfer : ScheduledTierRunMove → StackPrefixMove (Fin 90) ScheduledTierRunSymbol ScheduledTierRunLabel ScheduledTierRunRegister
  | .savePacket => scheduledTierRunMove 0 89 (by decide) (some scheduledTierRunBoundary) .savePacket (some (.move .restorePacket))
  | .restorePacket => scheduledTierRunMove 89 88 (by decide) none .restorePacket (some scheduledTierRunWorkerEntry)
  | .saveOutput => scheduledTierRunMove 88 89 (by decide) none .saveOutput (some (.move .emitOutput))
  | .emitOutput => scheduledTierRunMove 89 0 (by decide) none .emitOutput none

private def scheduledTierRunNext (label : ScheduledTierRunLabel) : ScheduledTierRunProgram := load (fun _ => scheduledTierRunInitial) (goto fun _ => label)

private def scheduledTierRunProgram (h : ℕ) : ScheduledTierRunLabel → ScheduledTierRunProgram
  | .frame label => StackIndexEmbedding.statement scheduledTierRunFrameSlots
      (scheduledTierRunFrameTag.returningStatement .inspect (ScheduledTierRunFrame.m label))
  | .worker label => StackIndexEmbedding.statement scheduledTierRunWorkerSlots
      (scheduledTierRunWorkerTag.returningStatement .separate ((ScheduledTierRunWorker h).m label))
  | .move phase => (scheduledTierRunTransfer phase).code
  | .inspect => peek 0 (fun _ => scheduledTierRunRegister) <|
      branch (fun r => decide (r.1 = some scheduledTierRunDone)) (load (fun _ => scheduledTierRunInitial) halt)
        (scheduledTierRunNext (.move .savePacket))
  | .separate => push 0 (fun _ => scheduledTierRunBoundary) (scheduledTierRunNext (.move .saveOutput))

/-- Frame and execute one decoded job while keeping its continuation on a passive tape. -/
abbrev steinerUnaryForestScheduledTierRunMachine (h : ℕ) : FinTM2 where
  K := Fin 90
  k₀ := 0
  k₁ := 0
  Γ _ := ScheduledTierRunSymbol
  Λ := ScheduledTierRunLabel
  σ := ScheduledTierRunRegister
  m := scheduledTierRunProgram h
  initialState := scheduledTierRunInitial
  main := scheduledTierRunFrameEntry

private def scheduledTierRunTapes (fields : List (Fin 90 × List ScheduledTierRunSymbol)) : Fin 90 → List ScheduledTierRunSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def scheduledTierRunCfg (h : ℕ) (label : Option ScheduledTierRunLabel) (fields : List (Fin 90 × List ScheduledTierRunSymbol)) :
    (steinerUnaryForestScheduledTierRunMachine h).Cfg := ⟨label,scheduledTierRunInitial,scheduledTierRunTapes fields⟩

private abbrev ScheduledTierNativeRun {h : ℕ} (a b : (steinerUnaryForestScheduledTierRunMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryForestScheduledTierRunMachine h).step a (some b) time

private def scheduledTierRunThen {h : ℕ} {a b c : (steinerUnaryForestScheduledTierRunMachine h).Cfg} {x y : ℕ}
    (first : ScheduledTierNativeRun (h := h) a b x) (second : ScheduledTierNativeRun (h := h) b c y) : ScheduledTierNativeRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def scheduledTierRunTick (h : ℕ) (label : ScheduledTierRunLabel) (next : Option ScheduledTierRunLabel)
    (a b : List (Fin 90 × List ScheduledTierRunSymbol))
    (step : TM2.stepAux (scheduledTierRunProgram h label) scheduledTierRunInitial (scheduledTierRunTapes a) = scheduledTierRunCfg h next b) :
    ScheduledTierNativeRun (h := h) (scheduledTierRunCfg h (some label) a) (scheduledTierRunCfg h next b) 1 := ⟨⟨1,congrArg some step⟩,le_rfl⟩

private noncomputable def scheduledTierRunFrameStage (h : ℕ) (input : SteinerForestScheduledTierFrameInput) :
    let raw := encodeSteinerForestScheduledTierFrame input
    let out := steinerUnaryForestScheduledTierFrameAnswer input
    ScheduledTierNativeRun (h := h) (scheduledTierRunCfg h (some scheduledTierRunFrameEntry) [(0,raw)])
      (scheduledTierRunCfg h (some .inspect) [(0,out)]) (5*raw.length) := by
  let raw := encodeSteinerForestScheduledTierFrame input
  let out := steinerUnaryForestScheduledTierFrameAnswer input
  let extra := scheduledTierRunTapes []
  have vacant (slot : Fin 7) : extra (scheduledTierRunFrameSlots slot) = [] := rfl
  have start := StackIndexEmbedding.mountedReturn_singleton scheduledTierRunFrameSlots scheduledTierRunFrameTag .inspect extra vacant rfl
    (initList ScheduledTierRunFrame raw) 0 raw scheduledTierRunFrameEntry scheduledTierRunInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton scheduledTierRunFrameSlots scheduledTierRunFrameTag .inspect extra vacant rfl
    (haltList ScheduledTierRunFrame out) 0 out .inspect scheduledTierRunInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run scheduledTierRunFrameSlots scheduledTierRunFrameTag .inspect extra
    (base := ScheduledTierRunFrame.m) (host := scheduledTierRunProgram h) (fun _ => rfl) (steinerUnaryForestScheduledTierFrameMachine_run input)
  rw [start,finish] at run
  exact run

private def scheduledTierRunMoveWhole (h : ℕ) (phase : ScheduledTierRunMove) (word : List ScheduledTierRunSymbol)
    (a b : List (Fin 90 × List ScheduledTierRunSymbol)) (delimiter : (scheduledTierRunTransfer phase).delimiter = none)
    (input : scheduledTierRunTapes a (scheduledTierRunTransfer phase).source = word)
    (output : (scheduledTierRunTransfer phase).afterTapes word [] (scheduledTierRunTapes a) = scheduledTierRunTapes b) :
    ScheduledTierNativeRun (h := h) (scheduledTierRunCfg h (some (.move phase)) a) (scheduledTierRunCfg h (scheduledTierRunTransfer phase).after b) (word.length+1) := by
  let part := scheduledTierRunTransfer phase
  have active : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = scheduledTierRunInitial := by cases phase <;> rfl
  have code : scheduledTierRunProgram h part.again = part.code := by rw [active]; rfl
  have run := part.runAll (host := scheduledTierRunProgram h) code word (scheduledTierRunTapes a) input delimiter
  rw [active,initial,show part.afterTapes _ _ _ = _ from output] at run
  exact run

private def scheduledTierRunPrepare (h : ℕ) (packet : List SteinerForestOriginalTierPacketSymbol) (later : List ScheduledTierRunSymbol) :
    let word := packet.map scheduledTierRunWorkerWire
    let raw := word++scheduledTierRunBoundary::later
    ScheduledTierNativeRun (h := h) (scheduledTierRunCfg h (some .inspect) [(0,raw)])
      (scheduledTierRunCfg h (some scheduledTierRunWorkerEntry) [(88,word),(0,later)]) (2*packet.length+3) := by
  let word := packet.map scheduledTierRunWorkerWire
  let raw := word++scheduledTierRunBoundary::later
  let start := scheduledTierRunTapes [(0,raw)]
  let saved := scheduledTierRunTapes [(89,word.reverse),(0,later)]
  have tick : ScheduledTierNativeRun (h := h) (scheduledTierRunCfg h (some .inspect) [(0,raw)])
      (scheduledTierRunCfg h (some (.move .savePacket)) [(0,raw)]) 1 := by
    refine scheduledTierRunTick h .inspect _ _ _ ?_
    cases packet <;> rfl
  let part := scheduledTierRunTransfer .savePacket
  have allowed (token : ScheduledTierRunSymbol) (present : token ∈ word) : part.accept (some token) = true := by
    obtain ⟨item,_,rfl⟩ := List.mem_map.mp present
    rfl
  have save := part.run (host := scheduledTierRunProgram h) rfl word (scheduledTierRunBoundary::later) start rfl allowed rfl
  have afterSave : part.afterTapes word (scheduledTierRunBoundary::later) start = saved := by
    change Function.update (Function.update start 89 ([]++word.reverse++[])) 0 later = _
    simp only [List.nil_append,List.append_nil]
    funext slot
    by_cases atInput : slot = 0 <;> by_cases atScratch : slot = 89 <;>
      simp [start,saved,scheduledTierRunTapes,Function.update,atInput,atScratch]
  rw [afterSave] at save
  have restore := scheduledTierRunMoveWhole h .restorePacket word.reverse [(89,word.reverse),(0,later)] [(88,word),(0,later)] rfl rfl (by
    change Function.update (Function.update saved 88 ([]++word.reverse.reverse++[])) 89 [] = _
    simp only [List.nil_append,List.append_nil,List.reverse_reverse]
    funext slot
    by_cases atInput : slot = 0 <;> by_cases atWorker : slot = 88 <;> by_cases atScratch : slot = 89 <;>
      simp [saved,scheduledTierRunTapes,Function.update,atInput,atWorker,atScratch])
  have run := scheduledTierRunThen (scheduledTierRunThen tick save) restore
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(word.length+1)+(word.reverse.length+1) ≤ 2*packet.length+3
  simp only [word,List.length_reverse,List.length_map]
  omega

private theorem scheduledTierRunWorkerSlot_ne_zero (slot : Fin 88) : scheduledTierRunWorkerSlots slot ≠ 0 := by
  intro wrong
  change Equiv.swap (0 : Fin 90) 88 (Fin.castLE (by decide) slot) = 0 at wrong
  have equal := (Equiv.swap (0 : Fin 90) 88).injective (wrong.trans (Equiv.swap_apply_right (0 : Fin 90) 88).symm)
  have value := congrArg Fin.val equal
  change slot.val = 88 at value
  omega

private noncomputable def scheduledTierRunWorkerStage (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords reply) (later : List ScheduledTierRunSymbol) :
    let raw := encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape coords
    let out := steinerUnaryForestOriginalTierFromPacketAnswer h graph arrivals coords reply
    ScheduledTierNativeRun (h := h) (scheduledTierRunCfg h (some scheduledTierRunWorkerEntry) [(88,raw.map scheduledTierRunWorkerWire),(0,later)])
      (scheduledTierRunCfg h (some .separate) [(88,out.map scheduledTierRunWorkerWire),(0,later)])
      ((steinerUnaryForestOriginalTierFromPacketClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape coords
  let out := steinerUnaryForestOriginalTierFromPacketAnswer h graph arrivals coords reply
  let extra := scheduledTierRunTapes [(0,later)]
  have vacant (slot : Fin 88) : extra (scheduledTierRunWorkerSlots slot) = [] := by
    change Function.update (fun _ : Fin 90 => []) 0 later (scheduledTierRunWorkerSlots slot) = []
    rw [Function.update_of_ne (scheduledTierRunWorkerSlot_ne_zero slot)]
  have start := StackIndexEmbedding.mountedReturn_mappedSingleton scheduledTierRunWorkerSlots scheduledTierRunWorkerTag .separate extra vacant
    (initList (ScheduledTierRunWorker h) raw) 0 raw scheduledTierRunWorkerEntry scheduledTierRunInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_mappedSingleton scheduledTierRunWorkerSlots scheduledTierRunWorkerTag .separate extra vacant
    (haltList (ScheduledTierRunWorker h) out) 0 out .separate scheduledTierRunInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (ScheduledTierRunWorker h) raw (some out) ((steinerUnaryForestOriginalTierFromPacketClock h).eval raw.length) :=
    steinerUnaryForestOriginalTierFromPacketMachine_run h graph arrivals tape coords reply valid
  have run := StackIndexEmbedding.mountedReturn_run scheduledTierRunWorkerSlots scheduledTierRunWorkerTag .separate extra
    (base := (ScheduledTierRunWorker h).m) (host := scheduledTierRunProgram h) (fun _ => rfl) child
  rw [start,finish] at run
  exact run

private def scheduledTierRunFinish (h : ℕ) (out : List SteinerForestOriginalTierPacketSymbol) (later : List ScheduledTierRunSymbol) :
    let word := out.map scheduledTierRunWorkerWire
    ScheduledTierNativeRun (h := h) (scheduledTierRunCfg h (some .separate) [(88,word),(0,later)])
      (scheduledTierRunCfg h none [(0,word++scheduledTierRunBoundary::later)]) (2*out.length+3) := by
  let word := out.map scheduledTierRunWorkerWire
  let tail := scheduledTierRunBoundary::later
  let separated : List (Fin 90 × List ScheduledTierRunSymbol) := [(88,word),(0,tail)]
  let saved : List (Fin 90 × List ScheduledTierRunSymbol) := [(89,word.reverse),(0,tail)]
  have tick : ScheduledTierNativeRun (h := h) (scheduledTierRunCfg h (some .separate) [(88,word),(0,later)])
      (scheduledTierRunCfg h (some (.move .saveOutput)) separated) 1 := by
    refine scheduledTierRunTick h .separate _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some (ScheduledTierRunLabel.move .saveOutput)) scheduledTierRunInitial)
    funext slot
    by_cases atInput : slot = 0 <;> by_cases atWorker : slot = 88 <;> simp [separated,tail,scheduledTierRunTapes,Function.update,atInput,atWorker]
  have save := scheduledTierRunMoveWhole h .saveOutput word separated saved rfl rfl (by
    change Function.update (Function.update (scheduledTierRunTapes separated) 89 ([]++word.reverse++[])) 88 [] = _
    simp only [List.nil_append,List.append_nil]
    funext slot
    by_cases atInput : slot = 0 <;> by_cases atWorker : slot = 88 <;> by_cases atScratch : slot = 89 <;>
      simp [separated,saved,scheduledTierRunTapes,Function.update,atInput,atWorker,atScratch])
  have restore := scheduledTierRunMoveWhole h .emitOutput word.reverse saved [(0,word++tail)] rfl rfl (by
    change Function.update (Function.update (scheduledTierRunTapes saved) 0 ([]++word.reverse.reverse++tail)) 89 [] = _
    simp only [List.nil_append,List.reverse_reverse]
    funext slot
    by_cases atInput : slot = 0 <;> by_cases atScratch : slot = 89 <;> simp [saved,scheduledTierRunTapes,Function.update,atInput,atScratch])
  have run := scheduledTierRunThen (scheduledTierRunThen tick save) restore
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(word.length+1)+(word.reverse.length+1) ≤ 2*out.length+3
  simp only [word,List.length_reverse,List.length_map]
  omega

private theorem scheduledTierRunInputLengths (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob) :
    let raw := encodeSteinerForestScheduledTierRun h graph arrivals tape ⟨n,job::rest⟩
    let packet := encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape (steinerForestScheduledTierCoordinates h graph.toFinset job member)
    let later := steinerForestRoundingJobLegAnswer h ⟨n,job::rest⟩
    packet.length ≤ raw.length ∧ later.length ≤ raw.length := by
  let raw := encodeSteinerForestScheduledTierRun h graph arrivals tape ⟨n,job::rest⟩
  let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
  let leg := encodeSteinerForestSeedLegCoordinates coords
  let packet := encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape coords
  let later := steinerForestRoundingJobLegAnswer h ⟨n,job::rest⟩
  let A := (steinerForestOriginalTierPacketHead h graph arrivals).length
  let B := (steinerForestOriginalTierPacketTail graph tape).length
  have rawSize : raw.length = A+B+later.length+2 := by
    simp only [raw,encodeSteinerForestScheduledTierRun,encodeSteinerForestScheduledTierFrame_ofStream,List.length_append,List.length_cons,List.length_map]
    change A+(B+(later.length+1)+1) = A+B+later.length+2
    omega
  have packetSize : packet.length = A+B+leg.length+2 := by
    simp only [packet,encodeSteinerUnaryForestOriginalTierFromPacket,steinerForestOriginalTierPacketInput,encodeSteinerForestOriginalTierPacket,
      List.length_append,List.length_cons,List.length_map]
    change A+(leg.length+(B+1)+1) = A+B+leg.length+2
    omega
  have legSize : leg.length ≤ later.length := by
    change leg.length ≤ (steinerForestRoundingJobLegAnswer h ⟨n,job::rest⟩).length
    rw [steinerForestRoundingJobLegAnswer_original h graph.toFinset job member rest]
    simp only [List.length_append,List.length_cons,List.length_map]
    change leg.length ≤ leg.length+((encodeSteinerForestRoundingJobStream ⟨n,rest⟩).length+1)+1
    omega
  change packet.length ≤ raw.length ∧ later.length ≤ raw.length
  omega

private theorem scheduledTierRunPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b bound
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)

/-- The fixed-height bound includes framing, running one worker, and transferring its output. -/
noncomputable def steinerUnaryForestScheduledTierRunClock (h : ℕ) : Polynomial ℕ :=
  Polynomial.C 7*Polynomial.X+steinerUnaryForestOriginalTierFromPacketClock h+
    Polynomial.C 2*steinerUnaryForestOriginalTierFromPacketFrame h+Polynomial.C 6

private theorem scheduledTierRunInit (h : ℕ) (word : List ScheduledTierRunSymbol) :
    scheduledTierRunCfg h (some scheduledTierRunFrameEntry) [(0,word)] = initList (steinerUnaryForestScheduledTierRunMachine h) word := by
  apply congrArg (TM2.Cfg.mk (some scheduledTierRunFrameEntry) scheduledTierRunInitial)
  funext slot
  by_cases zero : slot = 0
  · subst slot
    rfl
  · change Function.update (fun _ : Fin 90 => []) 0 word slot = (initList (steinerUnaryForestScheduledTierRunMachine h) word).stk slot
    rw [Function.update_of_ne zero]
    have different : slot ≠ (steinerUnaryForestScheduledTierRunMachine h).k₀ := zero
    simp only [initList,dite_eq_right different]

private theorem scheduledTierRunHalt (h : ℕ) (word : List ScheduledTierRunSymbol) :
    scheduledTierRunCfg h none [(0,word)] = haltList (steinerUnaryForestScheduledTierRunMachine h) word := by
  apply congrArg (TM2.Cfg.mk none scheduledTierRunInitial)
  funext slot
  by_cases zero : slot = 0
  · subst slot
    rfl
  · change Function.update (fun _ : Fin 90 => []) 0 word slot = (haltList (steinerUnaryForestScheduledTierRunMachine h) word).stk slot
    rw [Function.update_of_ne zero]
    have different : slot ≠ (steinerUnaryForestScheduledTierRunMachine h).k₁ := zero
    simp only [haltList,dite_eq_right different]

/-- The finished schedule returns only its original stop marker and makes no worker call. -/
noncomputable def steinerUnaryForestScheduledTierRunMachine_run_finished (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let raw := encodeSteinerForestScheduledTierRun h graph arrivals tape ⟨n,[]⟩
    TM2OutputsInTime (steinerUnaryForestScheduledTierRunMachine h) raw (some [scheduledTierRunDone])
      ((steinerUnaryForestScheduledTierRunClock h).eval raw.length) := by
  let input := steinerForestScheduledTierFrameInputOfStream h graph arrivals tape ⟨n,[]⟩
  let raw := encodeSteinerForestScheduledTierRun h graph arrivals tape ⟨n,[]⟩
  have frame := scheduledTierRunFrameStage h input
  have finished : ScheduledTierNativeRun (h := h) (scheduledTierRunCfg h (some .inspect) [(0,[scheduledTierRunDone])])
      (scheduledTierRunCfg h none [(0,[scheduledTierRunDone])]) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := scheduledTierRunThen frame finished
  change ScheduledTierNativeRun (h := h) (scheduledTierRunCfg h (some scheduledTierRunFrameEntry) [(0,raw)])
    (scheduledTierRunCfg h none [(0,[scheduledTierRunDone])]) _ at run
  rw [scheduledTierRunInit,scheduledTierRunHalt] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 5*raw.length+1 ≤ (steinerUnaryForestScheduledTierRunClock h).eval raw.length
  simp only [steinerUnaryForestScheduledTierRunClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  omega

/-- For the first scheduled job the complete tier run keeps the original coordinates and later jobs exactly. -/
noncomputable def steinerUnaryForestScheduledTierRunMachine_run_original (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob) :
    let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
    let raw := encodeSteinerForestScheduledTierRun h graph arrivals tape stream
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let reply := steinerForestScheduledTierOriginalReply h graph tape job member
    TM2OutputsInTime (steinerUnaryForestScheduledTierRunMachine h) raw (some (steinerForestScheduledTierRunAnswer h graph arrivals coords reply stream))
      ((steinerUnaryForestScheduledTierRunClock h).eval raw.length) := by
  let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
  let raw := encodeSteinerForestScheduledTierRun h graph arrivals tape stream
  let input := steinerForestScheduledTierFrameInputOfStream h graph arrivals tape stream
  let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
  let reply := steinerForestScheduledTierOriginalReply h graph tape job member
  let packet := encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape coords
  let out := steinerUnaryForestOriginalTierFromPacketAnswer h graph arrivals coords reply
  let later := (steinerForestRoundingJobLegAnswer h stream).map scheduledTierRunJobWire
  have frame := scheduledTierRunFrameStage h input
  have exactFrame : steinerUnaryForestScheduledTierFrameAnswer input = packet.map scheduledTierRunWorkerWire++scheduledTierRunBoundary::later :=
    steinerUnaryForestScheduledTierFrameAnswer_original h graph arrivals tape job member rest
  change ScheduledTierNativeRun (h := h) (scheduledTierRunCfg h (some scheduledTierRunFrameEntry) [(0,raw)])
    (scheduledTierRunCfg h (some .inspect) [(0,steinerUnaryForestScheduledTierFrameAnswer input)]) _ at frame
  rw [exactFrame] at frame
  have prepare := scheduledTierRunPrepare h packet later
  have valid := scheduledTierRunValid h graph tape job member
  have native := scheduledTierRunWorkerStage h graph arrivals tape coords reply valid later
  have finish := scheduledTierRunFinish h out later
  have run := scheduledTierRunThen (scheduledTierRunThen (scheduledTierRunThen frame prepare) native) finish
  change ScheduledTierNativeRun (h := h) (scheduledTierRunCfg h (some scheduledTierRunFrameEntry) [(0,raw)])
    (scheduledTierRunCfg h none [(0,steinerForestScheduledTierRunAnswer h graph arrivals coords reply stream)]) _ at run
  rw [scheduledTierRunInit,scheduledTierRunHalt] at run
  have fits : packet.length ≤ raw.length := (scheduledTierRunInputLengths h graph arrivals tape job member rest).1
  have worker : (steinerUnaryForestOriginalTierFromPacketClock h).eval packet.length ≤
      (steinerUnaryForestOriginalTierFromPacketClock h).eval raw.length := scheduledTierRunPolyMono _ fits
  have outSize : out.length ≤ (steinerUnaryForestOriginalTierFromPacketFrame h).eval packet.length :=
    steinerUnaryForestOriginalTierFromPacketAnswer_length_le h graph arrivals tape coords reply valid
  have outBound := outSize.trans (scheduledTierRunPolyMono _ fits)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 5*raw.length+(2*packet.length+3)+(steinerUnaryForestOriginalTierFromPacketClock h).eval packet.length+(2*out.length+3) ≤
    (steinerUnaryForestScheduledTierRunClock h).eval raw.length
  simp only [steinerUnaryForestScheduledTierRunClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  change out.length ≤ (steinerUnaryForestOriginalTierFromPacketFrame h).eval raw.length at outBound
  omega

/-- The response and the original continuation have a fixed-height polynomial size bound. -/
noncomputable def steinerUnaryForestScheduledTierRunFrameSize (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalTierFromPacketFrame h+Polynomial.X+Polynomial.C 1

theorem steinerForestScheduledTierRunAnswer_length_le (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob) :
    let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let reply := steinerForestScheduledTierOriginalReply h graph tape job member
    (steinerForestScheduledTierRunAnswer h graph arrivals coords reply stream).length ≤
      (steinerUnaryForestScheduledTierRunFrameSize h).eval (encodeSteinerForestScheduledTierRun h graph arrivals tape stream).length := by
  let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
  let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
  let reply := steinerForestScheduledTierOriginalReply h graph tape job member
  let raw := encodeSteinerForestScheduledTierRun h graph arrivals tape stream
  let packet := encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape coords
  let out := steinerUnaryForestOriginalTierFromPacketAnswer h graph arrivals coords reply
  let later := steinerForestRoundingJobLegAnswer h stream
  have bounds := scheduledTierRunInputLengths h graph arrivals tape job member rest
  have fits : packet.length ≤ raw.length := bounds.1
  have carry : later.length ≤ raw.length := bounds.2
  have outSize : out.length ≤ (steinerUnaryForestOriginalTierFromPacketFrame h).eval packet.length :=
    steinerUnaryForestOriginalTierFromPacketAnswer_length_le h graph arrivals tape coords reply (scheduledTierRunValid h graph tape job member)
  have outBound : out.length ≤ (steinerUnaryForestOriginalTierFromPacketFrame h).eval raw.length := outSize.trans (scheduledTierRunPolyMono _ fits)
  change (out.map scheduledTierRunWorkerWire++scheduledTierRunBoundary::later.map scheduledTierRunJobWire).length ≤
    (steinerUnaryForestScheduledTierRunFrameSize h).eval raw.length
  simp only [List.length_append,List.length_cons,List.length_map,steinerUnaryForestScheduledTierRunFrameSize,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  omega

end OnlineReachabilityPreservers
