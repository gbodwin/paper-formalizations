import OnlineReachabilityPreservers.SteinerUnaryThinPacketWriterMachine
import OnlineReachabilityPreservers.SteinerStackOutputSize

/-! Serve one already framed thin arrival, replacing the archived table and saving its record. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinLiveSymbol := SteinerThinTraceSymbol
private abbrev ThinLiveWord := List ThinLiveSymbol
private abbrev ThinLivePorts := Fin (76+2)
private abbrev ThinLiveSolver := steinerUnaryThinTraceMachine
private instance : Fintype ThinLiveSymbol := ThinLiveSolver.Γk₀Fin
private instance : DecidableEq ThinLiveSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool)))))
private instance : Fintype ThinLiveSolver.Λ := ThinLiveSolver.ΛFin
private instance : Fintype ThinLiveSolver.σ := ThinLiveSolver.σFin
private def thinLiveMark : ThinLiveSymbol := Sum.inl ()

private inductive ThinLiveLabel where
  | delimiter | sendTable | solve (state : ThinLiveSolver.Λ) | saveRecord | saveTable
  deriving Fintype

private abbrev ThinLiveRegister := Option ThinLiveSymbol × ThinLiveSolver.σ
private abbrev ThinLiveCode := StackMachineTag.Program ThinLivePorts ThinLiveSymbol ThinLiveLabel ThinLiveRegister
private def thinLiveInitial : ThinLiveRegister := (none,ThinLiveSolver.initialState)
private def thinLiveSee (seen : Option ThinLiveSymbol) : ThinLiveRegister := (seen,ThinLiveSolver.initialState)
private def thinLiveEntry : ThinLiveLabel := .solve ThinLiveSolver.main
private def thinLiveSlots : Fin 76 ↪ ThinLivePorts := Fin.castAddEmb 2

private def thinLiveTag : StackMachineTag ThinLiveSymbol ThinLiveSymbol ThinLiveSolver.Λ ThinLiveLabel
    ThinLiveSolver.σ ThinLiveRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,state)
  readRegister := Prod.snd
  writeLabel := .solve
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinLiveSendTable : StackPrefixMove ThinLivePorts ThinLiveSymbol ThinLiveLabel ThinLiveRegister where
  source := 76
  destination := 70
  apart := by decide
  delimiter := none
  insert := []
  again := .sendTable
  after := some thinLiveEntry
  initial := thinLiveInitial
  record := thinLiveSee
  read := Prod.fst
  read_record _ := rfl

private def thinLiveSaveRecord : StackPrefixMove ThinLivePorts ThinLiveSymbol ThinLiveLabel ThinLiveRegister where
  source := 75
  destination := 77
  apart := by decide
  delimiter := some thinLiveMark
  insert := []
  again := .saveRecord
  after := some .saveTable
  initial := thinLiveInitial
  record := thinLiveSee
  read := Prod.fst
  read_record _ := rfl

private def thinLiveSaveTable : StackPrefixMove ThinLivePorts ThinLiveSymbol ThinLiveLabel ThinLiveRegister where
  source := 75
  destination := 76
  apart := by decide
  delimiter := none
  insert := []
  again := .saveTable
  after := none
  initial := thinLiveInitial
  record := thinLiveSee
  read := Prod.fst
  read_record _ := rfl

private def thinLiveProgram : ThinLiveLabel → ThinLiveCode
  | .delimiter => push 70 (fun _ => thinLiveMark) (load (fun _ => thinLiveInitial) (goto fun _ => .sendTable))
  | .sendTable => thinLiveSendTable.code
  | .solve state => StackIndexEmbedding.statement thinLiveSlots
    (thinLiveTag.returningStatement .saveRecord (ThinLiveSolver.m state))
  | .saveRecord => thinLiveSaveRecord.code
  | .saveTable => thinLiveSaveTable.code

/-- Mount the checked native thin solver on one current packet and the live table. -/
abbrev steinerUnaryThinLiveSolveMachine : FinTM2 where
  K := ThinLivePorts
  k₀ := 70
  k₁ := 77
  Γ _ := ThinLiveSymbol
  Λ := ThinLiveLabel
  σ := ThinLiveRegister
  main := .delimiter
  initialState := thinLiveInitial
  m := thinLiveProgram

private abbrev ThinLiveHost := steinerUnaryThinLiveSolveMachine
private structure ThinLiveFields where
  packet : ThinLiveWord := []
  reply : ThinLiveWord := []
  table : ThinLiveWord := []
  records : ThinLiveWord := []

private def thinLiveTapes (f : ThinLiveFields) : ThinLivePorts → ThinLiveWord := fun i =>
  if i=70 then f.packet else if i=75 then f.reply else if i=76 then f.table else if i=77 then f.records else []
private def thinLiveCfg (label : Option ThinLiveLabel) (f : ThinLiveFields) : ThinLiveHost.Cfg :=
  ⟨label,thinLiveInitial,thinLiveTapes f⟩
private abbrev ThinLiveRun (first last : ThinLiveHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinLiveHost.step first (some last) ticks

/-- The current packet and the reversed table and record archives are supplied on separate tapes. -/
def steinerUnaryThinLiveSolveStart (packet table records : ThinLiveWord) : ThinLiveHost.Cfg :=
  thinLiveCfg (some .delimiter) {packet,table,records}

/-- The work tapes are empty after archiving the new table and record stream. -/
def steinerUnaryThinLiveSolveHalted (table records : ThinLiveWord) : ThinLiveHost.Cfg :=
  thinLiveCfg none {table,records}

private theorem thinLiveSetPacket (f : ThinLiveFields) (word : ThinLiveWord) :
    Function.update (thinLiveTapes f) 70 word=thinLiveTapes {f with packet := word} := by
  funext i
  by_cases atPacket : i=70 <;> simp [thinLiveTapes,Function.update,atPacket]
private theorem thinLiveSetAnswer (f : ThinLiveFields) (word : ThinLiveWord) :
    Function.update (thinLiveTapes f) 75 word=thinLiveTapes {f with reply := word} := by
  funext i
  by_cases atReply : i=75
  · subst i; rfl
  · simp [thinLiveTapes,Function.update,atReply]
private theorem thinLiveSetTable (f : ThinLiveFields) (word : ThinLiveWord) :
    Function.update (thinLiveTapes f) 76 word=thinLiveTapes {f with table := word} := by
  funext i
  by_cases atTable : i=76
  · subst i; rfl
  · simp [thinLiveTapes,Function.update,atTable]
private theorem thinLiveSetRecords (f : ThinLiveFields) (word : ThinLiveWord) :
    Function.update (thinLiveTapes f) 77 word=thinLiveTapes {f with records := word} := by
  funext i
  by_cases atRecords : i=77
  · subst i; rfl
  · simp [thinLiveTapes,Function.update,atRecords]

private def thinLiveThen {first middle last : ThinLiveHost.Cfg} {x y : ℕ}
    (before : ThinLiveRun first middle x) (after : ThinLiveRun middle last y) : ThinLiveRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- Encode a fractional table in the actual trace solver's data alphabet. -/
def steinerUnaryThinLiveTable (table : List (List Bool)) : ThinLiveWord :=
  ((encodeSteinerUnaryBitCells table).map steinerGraphSeedWordSymbol).map Sum.inr

private def thinLiveFraming (packet table records : ThinLiveWord) :
    ThinLiveRun (steinerUnaryThinLiveSolveStart packet table.reverse records)
      (thinLiveCfg (some thinLiveEntry) {packet := table++thinLiveMark::packet,records}) (table.length+2) := by
  let marked : ThinLiveFields := {packet := thinLiveMark::packet,table := table.reverse,records}
  have put : ThinLiveRun (steinerUnaryThinLiveSolveStart packet table.reverse records)
      (thinLiveCfg (some .sendTable) marked) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some .sendTable,thinLiveInitial,
      Function.update (thinLiveTapes {packet,table := table.reverse,records}) 70 (thinLiveMark::packet)⟩ : ThinLiveHost.Cfg)=_
    rw [thinLiveSetPacket]
    rfl
  have send := thinLiveSendTable.runAll (host := thinLiveProgram) rfl table.reverse (thinLiveTapes marked) rfl rfl
  change ThinLiveRun (thinLiveCfg (some .sendTable) marked)
    ⟨some thinLiveEntry,thinLiveInitial,Function.update (Function.update (thinLiveTapes marked)
      70 ([]++table.reverse.reverse++thinLiveMark::packet)) 76 []⟩ (table.reverse.length+1) at send
  have moved : ThinLiveRun (thinLiveCfg (some .sendTable) marked)
      (thinLiveCfg (some thinLiveEntry) {packet := table++thinLiveMark::packet,records}) (table.length+1) := by
    simpa only [marked,List.nil_append,List.reverse_reverse,List.length_reverse,thinLiveSetPacket,thinLiveSetTable,thinLiveCfg] using send
  simpa only [show 1+(table.length+1)=table.length+2 by omega] using thinLiveThen put moved

private noncomputable def thinLiveSolverRun {input output : ThinLiveWord} {time : ℕ} (records : ThinLiveWord)
    (run : TM2OutputsInTime ThinLiveSolver input (some output) time) :
    ThinLiveRun (thinLiveCfg (some thinLiveEntry) {packet := input,records})
      (thinLiveCfg (some .saveRecord) {reply := output,records}) time := by
  let extras := thinLiveTapes {records := records}
  have free (i : Fin 76) : extras (thinLiveSlots i)=[] := by
    have notRecords : thinLiveSlots i≠77 := by
      intro same
      have valEq := congrArg Fin.val same
      change i.val=77 at valEq
      omega
    simp [extras,thinLiveTapes,notRecords]
  have entered := StackIndexEmbedding.mountedReturn_singleton thinLiveSlots thinLiveTag .saveRecord extras free rfl
    (initList ThinLiveSolver input) 70 input thinLiveEntry thinLiveInitial rfl rfl (fun _ => rfl)
  have returned := StackIndexEmbedding.mountedReturn_singleton thinLiveSlots thinLiveTag .saveRecord extras free rfl
    (haltList ThinLiveSolver output) 75 output .saveRecord thinLiveInitial rfl rfl (fun _ => rfl)
  have trace := StackIndexEmbedding.mountedReturn_run thinLiveSlots thinLiveTag .saveRecord extras
    (base := ThinLiveSolver.m) (host := thinLiveProgram) (fun _ => rfl) run
  rw [entered,returned] at trace
  change ThinLiveRun ⟨some thinLiveEntry,thinLiveInitial,Function.update extras 70 input⟩
    ⟨some .saveRecord,thinLiveInitial,Function.update extras 75 output⟩ time at trace
  simpa only [extras,thinLiveSetPacket,thinLiveSetAnswer,thinLiveCfg] using trace

private def thinLiveArchive (record table saved : ThinLiveWord) (separate : thinLiveMark∉record) :
    ThinLiveRun (thinLiveCfg (some .saveRecord) {reply := record++thinLiveMark::table,records := saved})
      (steinerUnaryThinLiveSolveHalted table.reverse (record.reverse++saved)) (record.length+table.length+2) := by
  let pending : ThinLiveFields := {reply := record++thinLiveMark::table,records := saved}
  let committed : ThinLiveFields := {reply := table,records := record.reverse++saved}
  have scan := thinLiveSaveRecord.run (host := thinLiveProgram) rfl record (thinLiveMark::table)
    (thinLiveTapes pending) rfl (fun symbol member => by
      have different : symbol≠thinLiveMark := fun equal => separate (equal ▸ member)
      simp [StackPrefixMove.accept,thinLiveSaveRecord,different]) rfl
  change ThinLiveRun (thinLiveCfg (some .saveRecord) pending)
    ⟨some .saveTable,thinLiveInitial,Function.update (Function.update (thinLiveTapes pending)
      77 ([]++record.reverse++saved)) 75 table⟩ (record.length+1) at scan
  have copied : ThinLiveRun (thinLiveCfg (some .saveRecord) pending) (thinLiveCfg (some .saveTable) committed) (record.length+1) := by
    simpa only [pending,committed,List.nil_append,thinLiveSetRecords,thinLiveSetAnswer,thinLiveCfg] using scan
  have store := thinLiveSaveTable.runAll (host := thinLiveProgram) rfl table (thinLiveTapes committed) rfl rfl
  change ThinLiveRun (thinLiveCfg (some .saveTable) committed)
    ⟨none,thinLiveInitial,Function.update (Function.update (thinLiveTapes committed) 76 ([]++table.reverse++[])) 75 []⟩
    (table.length+1) at store
  have ended : ThinLiveRun (thinLiveCfg (some .saveTable) committed)
      (steinerUnaryThinLiveSolveHalted table.reverse (record.reverse++saved)) (table.length+1) := by
    simpa only [committed,List.nil_append,List.append_nil,thinLiveSetTable,thinLiveSetAnswer,thinLiveCfg,
      steinerUnaryThinLiveSolveHalted] using store
  simpa only [show record.length+1+(table.length+1)=record.length+table.length+2 by omega] using thinLiveThen copied ended

/-- The returned service and exact cut count occupy one record in the live trace. -/
def steinerUnaryThinLiveRecord {n : ℕ} (samples : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (updated : List (List Bool) × ℕ) (demand : Fin n × Fin n) : ThinLiveWord :=
  (steinerUnaryThinRoundedServiceAnswer samples factor updated.1 demand.1 demand.2++
    steinerGraphSeedEarlyDivider::(List.replicate updated.2 (steinerGraphSeedWordSymbol (some true))++
      [steinerGraphSeedWordSymbol none])).map Sum.inr

/-- Bound the mounted solver and the linear transfers of its actual input and output. -/
noncomputable def steinerUnaryThinLiveSolveTime (size : ℕ) : ℕ :=
  (steinerFinTM2PushBound ThinLiveSolver+1)*steinerUnaryThinTraceTime size+2*size+4

/-- The transition bound is a single polynomial in the framed current arrival. -/
noncomputable def steinerUnaryThinLiveSolveClock : Polynomial ℕ :=
  Polynomial.C (steinerFinTM2PushBound ThinLiveSolver+1)*steinerUnaryThinTraceMachine_polytime.time+
    Polynomial.C 2*Polynomial.X+Polynomial.C 4

theorem steinerUnaryThinLiveSolveClock_eval (size : ℕ) :
    steinerUnaryThinLiveSolveClock.eval size=steinerUnaryThinLiveSolveTime size := by
  simp only [steinerUnaryThinLiveSolveClock,steinerUnaryThinLiveSolveTime,steinerUnaryThinTraceMachine_polytime,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  rfl

/-- Solve the current thin request with its actual live table and preserve all earlier records. -/
noncomputable def steinerUnaryThinLiveSolveMachine_run {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ)
    (saved : ThinLiveWord) :
    let fields := steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply
    let packet := steinerUnaryThinPacketWriterAnswer fields
    let initial := steinerUnaryThinLiveTable cells
    let updated := steinerThinLoadStep arcs keys cells ceiling demand supply
    let service := steinerUnaryThinLiveRecord samples factor updated demand
    let ending := steinerUnaryThinLiveTable updated.1
    ThinLiveRun (steinerUnaryThinLiveSolveStart packet initial.reverse saved)
      (steinerUnaryThinLiveSolveHalted ending.reverse (service.reverse++saved))
      (steinerUnaryThinLiveSolveTime (initial.length+packet.length+1)) := by
  intro fields packet initial updated service ending
  let input := encodeSteinerUnaryThinTrace arcs keys cells ceiling factor samples [demand] supply
  let output := steinerUnaryThinTraceAnswer arcs keys cells ceiling factor samples [demand] supply
  have frame : input=initial++thinLiveMark::packet := by
    let pair := encodeSteinerUnaryThinDemandCellFrame arcs keys ceiling factor samples demand supply
    have exactPacket : packet=pair.1.map Sum.inr++thinLiveMark::(pair.2.map Sum.inr++[thinLiveMark]) :=
      steinerUnaryThinPacketWriterAnswer_eq arcs keys ceiling factor samples demand supply
    change initial++thinLiveMark::((pair.1.map Sum.inr++thinLiveMark::(pair.2.map Sum.inr++[thinLiveMark]))++[]) = _
    rw [List.append_nil,exactPacket]
  have answer : output=service++thinLiveMark::ending := by
    change (service++[])++thinLiveMark::ending = _
    rw [List.append_nil]
  let size := initial.length+packet.length+1
  have length : input.length=size := by rw [frame]; simp only [size,List.length_append,List.length_cons]; omega
  have solve : TM2OutputsInTime ThinLiveSolver input (some output) (steinerUnaryThinTraceTime input.length) :=
    steinerUnaryThinTraceMachine_run arcs keys cells ceiling factor samples [demand] supply
  have transfer := thinLiveFraming packet initial saved
  have call := thinLiveSolverRun saved solve
  rw [length,frame,answer] at call
  have safe : thinLiveMark∉service := by simp [service,steinerUnaryThinLiveRecord,thinLiveMark]
  have archive := thinLiveArchive service ending saved safe
  have all := thinLiveThen (thinLiveThen transfer call) archive
  have growth := steinerFinTM2OutputLength_le ThinLiveSolver solve
  rw [answer,length,List.length_append,List.length_cons] at growth
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change initial.length+2+steinerUnaryThinTraceTime size+(service.length+ending.length+2)≤steinerUnaryThinLiveSolveTime size
  unfold steinerUnaryThinLiveSolveTime
  rw [Nat.add_mul,Nat.one_mul]
  have tableFits : initial.length≤size := by dsimp only [size]; omega
  omega

theorem steinerUnaryThinLiveSolveStart_stk (packet table records : ThinLiveWord) :
    (steinerUnaryThinLiveSolveStart packet table records).stk =
      fun i => if i=70 then packet else if i=76 then table else if i=77 then records else [] := by
  funext i
  by_cases packetPort : i=70
  · subst i; rfl
  by_cases replyPort : i=75
  · subst i; rfl
  simp only [steinerUnaryThinLiveSolveStart,thinLiveCfg,thinLiveTapes,packetPort,replyPort,ite_false]

theorem steinerUnaryThinLiveSolveHalted_stk (table records : ThinLiveWord) :
    (steinerUnaryThinLiveSolveHalted table records).stk =
      fun i => if i=76 then table else if i=77 then records else [] := by
  funext i
  by_cases packetPort : i=70
  · subst i; rfl
  by_cases replyPort : i=75
  · subst i; rfl
  simp only [steinerUnaryThinLiveSolveHalted,thinLiveCfg,thinLiveTapes,packetPort,replyPort,ite_false]

end OnlineReachabilityPreservers
