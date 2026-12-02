import OnlineReachabilityPreservers.SteinerUnaryThinTraceForFactor

/-! Pass the actual prepared thin trace through native archive collection and graph selection. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinPipelineTrace := steinerUnaryThinTraceMachine
private abbrev ThinPipelineFold := steinerUnaryThinReplyFoldMachine
private abbrev ThinPipelineChoose := steinerUnaryThinReplyChooseGraphMachine
private abbrev ThinPipelineWord := List SteinerThinTraceSymbol
private abbrev ThinPipelinePorts := Fin (76+7)
private abbrev ThinPipelineTapes := ThinPipelinePorts → ThinPipelineWord

private instance : Fintype ThinPipelineTrace.Λ := ThinPipelineTrace.ΛFin
private instance : Fintype ThinPipelineTrace.σ := ThinPipelineTrace.σFin
private instance : Fintype ThinPipelineFold.Λ := ThinPipelineFold.ΛFin
private instance : Fintype ThinPipelineChoose.Λ := ThinPipelineChoose.ΛFin
private instance : Fintype SteinerThinTraceSymbol := ThinPipelineTrace.Γk₀Fin
private instance : Inhabited SteinerThinTraceSymbol := ⟨Sum.inl ()⟩
private instance : DecidableEq SteinerThinTraceSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool)))))

private inductive ThinPipelineLabel where
  | trace (state : ThinPipelineTrace.Λ)
  | readArchive | reverseArchive
  | collect (state : ThinPipelineFold.Λ)
  | choose (state : ThinPipelineChoose.Λ)
  | finish
  deriving Fintype

private abbrev ThinPipelineRegister := Option SteinerThinTraceSymbol × ThinPipelineTrace.σ
private abbrev ThinPipelineCode :=
  StackMachineTag.Program ThinPipelinePorts SteinerThinTraceSymbol ThinPipelineLabel ThinPipelineRegister

private def thinPipelineInitial : ThinPipelineRegister := (none, ThinPipelineTrace.initialState)
private def thinPipelineRecord (value : Option SteinerThinTraceSymbol) : ThinPipelineRegister :=
  (value, ThinPipelineTrace.initialState)

private def thinPipelineTraceSlots : Fin 76 ↪ ThinPipelinePorts := Fin.castAddEmb 7
private def thinPipelineFoldSlots : Fin 5 ↪ ThinPipelinePorts := (Fin.castAddEmb 2).trans (Fin.natAddEmb 76)
private def thinPipelineChooseSlots : Fin 5 ↪ ThinPipelinePorts where
  toFun := ![79,81,78,82,80]
  inj' := by
    intro a b equal
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def thinPipelineTraceTag :
    StackMachineTag SteinerThinTraceSymbol SteinerThinTraceSymbol ThinPipelineTrace.Λ ThinPipelineLabel
      ThinPipelineTrace.σ ThinPipelineRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun value => (none, value)
  readRegister := Prod.snd
  writeLabel := .trace
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinPipelineRecordTag {L : Type} (label : L → ThinPipelineLabel) :
    StackMachineTag SteinerThinTraceSymbol SteinerThinTraceSymbol L ThinPipelineLabel
      (Option SteinerThinTraceSymbol) ThinPipelineRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := thinPipelineRecord
  readRegister := Prod.fst
  writeLabel := label
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinPipelineCollectEntry : ThinPipelineLabel := .collect ThinPipelineFold.main
private def thinPipelineChooseEntry : ThinPipelineLabel := .choose ThinPipelineChoose.main

private def thinPipelineReadArchive :
    StackPrefixMove ThinPipelinePorts SteinerThinTraceSymbol ThinPipelineLabel ThinPipelineRegister where
  source := 75
  destination := 82
  apart := by decide
  delimiter := some (Sum.inl ())
  insert := []
  again := .readArchive
  after := some .reverseArchive
  initial := thinPipelineInitial
  record := thinPipelineRecord
  read := Prod.fst
  read_record _ := rfl

private def thinPipelineReverseArchive :
    StackPrefixMove ThinPipelinePorts SteinerThinTraceSymbol ThinPipelineLabel ThinPipelineRegister where
  source := 82
  destination := 76
  apart := by decide
  delimiter := none
  insert := []
  again := .reverseArchive
  after := some thinPipelineCollectEntry
  initial := thinPipelineInitial
  record := thinPipelineRecord
  read := Prod.fst
  read_record _ := rfl

private def thinPipelineProgram : ThinPipelineLabel → ThinPipelineCode
  | .trace state => StackIndexEmbedding.statement thinPipelineTraceSlots
      (thinPipelineTraceTag.returningStatement .readArchive (ThinPipelineTrace.m state))
  | .readArchive => thinPipelineReadArchive.code
  | .reverseArchive => thinPipelineReverseArchive.code
  | .collect state => StackIndexEmbedding.statement thinPipelineFoldSlots
      ((thinPipelineRecordTag .collect).returningStatement thinPipelineChooseEntry (ThinPipelineFold.m state))
  | .choose state => StackIndexEmbedding.statement thinPipelineChooseSlots
      ((thinPipelineRecordTag .choose).returningStatement .finish (ThinPipelineChoose.m state))
  | .finish => load (fun _ => thinPipelineInitial) halt

/-- Run the trace, transfer its archive in chronological order, and choose the output graph. -/
abbrev steinerUnaryThinPreparedPipelineMachine : FinTM2 where
  K := ThinPipelinePorts
  k₀ := 70
  k₁ := 78
  Γ _ := SteinerThinTraceSymbol
  Λ := ThinPipelineLabel
  σ := ThinPipelineRegister
  main := .trace ThinPipelineTrace.main
  initialState := thinPipelineInitial
  m := thinPipelineProgram

private abbrev ThinPipelineHost := steinerUnaryThinPreparedPipelineMachine
private abbrev ThinPipelineRun (first last : ThinPipelineHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinPipelineHost.step first (some last) time

private def thinPipelineTapes (trace : Fin 76 → ThinPipelineWord) (fold : Fin 5 → ThinPipelineWord)
    (original scratch : ThinPipelineWord) (port : ThinPipelinePorts) : ThinPipelineWord :=
  Fin.addCases (motive := fun _ => ThinPipelineWord) trace
    (fun i => Fin.addCases (motive := fun _ => ThinPipelineWord) fold ![original,scratch] i) port

private def thinPipelineCfg (state : Option ThinPipelineLabel) (tapes : ThinPipelineTapes) : ThinPipelineHost.Cfg :=
  ⟨state,thinPipelineInitial,tapes⟩

/-- The fallback word starts reversed and the opaque carry starts in the collector bank. -/
def steinerUnaryThinPreparedPipelineStart (frame original carry : ThinPipelineWord) : ThinPipelineHost.Cfg :=
  thinPipelineCfg (some ThinPipelineHost.main)
    (thinPipelineTapes (initList ThinPipelineTrace frame).stk (fun i => if i=4 then carry else []) original.reverse [])

private def thinPipelineThen {first middle last : ThinPipelineHost.Cfg} {a b : ℕ}
    (beginning : ThinPipelineRun first middle a) (ending : ThinPipelineRun middle last b) :
    ThinPipelineRun first last (a+b) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ beginning ending

private def thinPipelineArchives (tapes : ThinPipelineTapes) (archive table : ThinPipelineWord) : ThinPipelineTapes :=
  Function.update (Function.update tapes 75 table) 76 archive

/-- The two native moves put the full archive on the collector input and leave the table in place. -/
private def thinPipelineMoveRun (tapes : ThinPipelineTapes) (archive table : ThinPipelineWord)
    (source : tapes 75 = archive ++ Sum.inl ()::table)
    (scratch : tapes 82 = []) (target : tapes 76 = [])
    (safe : ∀ x ∈ archive, x ≠ Sum.inl ()) :
    ThinPipelineRun (thinPipelineCfg (some .readArchive) tapes)
      (thinPipelineCfg (some thinPipelineCollectEntry) (thinPipelineArchives tapes archive table))
      (2*archive.length+2) := by
  let read := thinPipelineReadArchive
  let reverse := thinPipelineReverseArchive
  let middle := Function.update (Function.update tapes 82 archive.reverse) 75 table
  have allowed : ∀ x ∈ archive, read.accept (some x) = true := by
    intro x on
    simp [read,thinPipelineReadArchive,StackPrefixMove.accept,safe x on]
  have first := read.run (host := thinPipelineProgram) rfl archive (Sum.inl ()::table) tapes source allowed rfl
  have readLayout : read.afterTapes archive (Sum.inl ()::table) tapes = middle := by
    simp [read,thinPipelineReadArchive,StackPrefixMove.afterTapes,scratch,middle]
  change ThinPipelineRun (thinPipelineCfg (some .readArchive) tapes)
    (thinPipelineCfg (some .reverseArchive) (read.afterTapes archive (Sum.inl ()::table) tapes)) (archive.length+1) at first
  rw [readLayout] at first
  have second := reverse.runAll (host := thinPipelineProgram) rfl archive.reverse middle
    (by simp [reverse,thinPipelineReverseArchive,middle]) rfl
  have reversed : reverse.afterTapes archive.reverse [] middle = thinPipelineArchives tapes archive table := by
    funext i
    simp only [reverse,thinPipelineReverseArchive,StackPrefixMove.afterTapes,List.nil_append,List.reverse_reverse,
      List.tail_nil,middle,thinPipelineArchives]
    by_cases atScratch : i = 82 <;> by_cases atCollector : i = 76 <;>
      simp_all [Function.update_apply]
  change ThinPipelineRun (thinPipelineCfg (some .reverseArchive) middle)
    (thinPipelineCfg (some thinPipelineCollectEntry) (reverse.afterTapes archive.reverse [] middle))
    (archive.reverse.length+1) at second
  rw [reversed,List.length_reverse] at second
  simpa only [Nat.two_mul,Nat.add_assoc,Nat.add_left_comm] using thinPipelineThen first second

private theorem thinPipelineTraceMount (low : Fin 76 → ThinPipelineWord) (fold : Fin 5 → ThinPipelineWord)
    (original scratch : ThinPipelineWord) :
    StackIndexEmbedding.tapesAt thinPipelineTraceSlots (fun i => (low i).map id)
      (thinPipelineTapes (fun _ => []) fold original scratch) = thinPipelineTapes low fold original scratch := by
  simp only [List.map_id]
  funext port
  refine Fin.addCases (m := 76) (n := 7) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinPipelineTraceSlots low (thinPipelineTapes (fun _ => []) fold original scratch)
      (thinPipelineTraceSlots i) = _
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinPipelineTapes,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinPipelineTapes,Fin.addCases_right]
    · intro j eq
      have values := congrArg Fin.val eq
      change j.val = 76+i.val at values
      omega

private theorem thinPipelineTraceMounted
    (state : ThinPipelineTrace.Cfg) (st : ThinPipelineLabel) (original carry : ThinPipelineWord)
    (label : (thinPipelineTraceTag.returningConfiguration .readArchive state).l = some st)
    (initial : state.var = ThinPipelineTrace.initialState) :
    StackIndexEmbedding.mountedReturn thinPipelineTraceSlots thinPipelineTraceTag .readArchive
      (thinPipelineTapes (fun _ => []) (fun i => if i=4 then carry else []) original.reverse []) state =
    thinPipelineCfg (some st)
      (thinPipelineTapes state.stk (fun i => if i=4 then carry else []) original.reverse []) := by
  change (⟨(thinPipelineTraceTag.returningConfiguration .readArchive state).l,
    (none,state.var),StackIndexEmbedding.tapesAt thinPipelineTraceSlots (fun i => (state.stk i).map id)
      (thinPipelineTapes (fun _ => []) (fun i => if i=4 then carry else []) original.reverse [])⟩ : ThinPipelineHost.Cfg) = _
  rw [label, initial, thinPipelineTraceMount]
  rfl

private noncomputable def thinPipelineTraceRun (frame output original carry : ThinPipelineWord) (steps : ℕ)
    (run : TM2OutputsInTime ThinPipelineTrace frame (some output) steps) :
    ThinPipelineRun (steinerUnaryThinPreparedPipelineStart frame original carry)
      (thinPipelineCfg (some .readArchive)
        (thinPipelineTapes (haltList ThinPipelineTrace output).stk (fun i => if i=4 then carry else []) original.reverse []))
      steps := by
  let first := initList ThinPipelineTrace frame
  let last := haltList ThinPipelineTrace output
  let high := thinPipelineTapes (fun _ => []) (fun i => if i=4 then carry else []) original.reverse []
  have base : EvalsToInTime ThinPipelineTrace.step first (some last) steps := run
  have host := StackIndexEmbedding.mountedReturn_run thinPipelineTraceSlots thinPipelineTraceTag
    .readArchive high (base := ThinPipelineTrace.m) (host := thinPipelineProgram) (fun _ => rfl) base
  rw [thinPipelineTraceMounted first ThinPipelineHost.main original carry rfl rfl,
      thinPipelineTraceMounted last .readArchive original carry rfl rfl] at host
  exact host

private theorem thinPipelineServiceRecord_safe {n : ℕ} (reply : SteinerThinServiceReply n) :
    (Sum.inl () : SteinerThinTraceSymbol) ∉
      encodeSteinerUnaryThinServiceRecord reply.miss reply.rounded reply.cuts := by
  change (Sum.inl () : SteinerThinTraceSymbol) ∉
    Sum.inr (steinerGraphSeedWordSymbol (some reply.miss)) ::
      ((encodeSteinerUnaryCutRowStream reply.rounded).map Sum.inr ++
        Sum.inr steinerGraphSeedEarlyDivider ::
          (List.replicate reply.cuts (Sum.inr (steinerGraphSeedWordSymbol (some true))) ++
            [Sum.inr (steinerGraphSeedWordSymbol none)]))
  simp

private theorem thinPipelineArchiveSafe {n : ℕ} (replies : List (SteinerThinServiceReply n)) :
    ∀ x ∈ encodeSteinerUnaryThinReplyRecords replies, x ≠ Sum.inl () := by
  intro x found h
  subst x
  obtain ⟨reply,_,present⟩ := List.mem_flatMap.mp found
  exact thinPipelineServiceRecord_safe reply present

private theorem thinPipelineMoveChart (archive table original carry : ThinPipelineWord) :
    thinPipelineArchives
      (thinPipelineTapes (haltList ThinPipelineTrace (archive++Sum.inl ()::table)).stk
        (fun i => if i=4 then carry else []) original.reverse []) archive table =
      thinPipelineTapes (haltList ThinPipelineTrace table).stk
        (steinerUnaryThinReplyFoldReady archive [] [] carry).stk original.reverse [] := by
  funext port
  refine Fin.addCases (m := 76) (n := 7) ?_ ?_ port
  · intro i
    have outside : Fin.castAdd 7 i ≠ (76 : ThinPipelinePorts) := by
      intro same
      have values := congrArg Fin.val same
      change i.val=76 at values
      omega
    by_cases atOutput : i=(75 : Fin 76)
    · subst i
      rw [thinPipelineArchives, Function.update_of_ne outside]
      change (Function.update (_ : ThinPipelineTapes) (75 : ThinPipelinePorts) table) (75 : ThinPipelinePorts) =
        thinPipelineTapes (haltList ThinPipelineTrace table).stk
        (steinerUnaryThinReplyFoldReady archive [] [] carry).stk original.reverse [] (Fin.castAdd 7 (75 : Fin 76))
      rw [Function.update_self]
      simp only [thinPipelineTapes,Fin.addCases_left]
      rfl
    · have other : Fin.castAdd 7 i ≠ (75 : ThinPipelinePorts) := by
        intro same
        apply atOutput
        have values := congrArg Fin.val same
        exact Fin.ext values
      simp [thinPipelineArchives,thinPipelineTapes,haltList,ThinPipelineTrace,atOutput,outside,other]
  · intro i
    fin_cases i <;> rfl

private theorem thinPipelineFoldMount (low : Fin 76 → ThinPipelineWord) (active : Fin 5 → ThinPipelineWord)
    (original : ThinPipelineWord) :
    StackIndexEmbedding.tapesAt thinPipelineFoldSlots (fun i => (active i).map id)
      (thinPipelineTapes low (fun _ => []) original.reverse []) =
    thinPipelineTapes low active original.reverse [] := by
  simp only [List.map_id]
  funext port
  refine Fin.addCases (m := 76) (n := 7) ?_ ?_ port
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinPipelineTapes,Fin.addCases_left]
    · intro j same
      have values := congrArg Fin.val same
      change 76+j.val=i.val at values
      omega
  · intro high
    refine Fin.addCases (m := 5) (n := 2) ?_ ?_ high
    · intro i
      simp only [thinPipelineTapes,Fin.addCases_right,Fin.addCases_left]
      change StackIndexEmbedding.tapesAt thinPipelineFoldSlots active
        (thinPipelineTapes low (fun _ => []) original.reverse []) (thinPipelineFoldSlots i) = active i
      exact StackIndexEmbedding.tapesAt_image _ _ _ _
    · intro i
      rw [StackIndexEmbedding.tapesAt_extra]
      · simp only [thinPipelineTapes,Fin.addCases_right]
      · intro j same
        have values := congrArg Fin.val same
        change 76+j.val=76+(5+i.val) at values
        omega

private theorem thinPipelineFoldMounted (low : Fin 76 → ThinPipelineWord) (state : ThinPipelineFold.Cfg)
    (next : ThinPipelineLabel) (original : ThinPipelineWord)
    (label : ((thinPipelineRecordTag .collect).returningConfiguration thinPipelineChooseEntry state).l = some next)
    (initial : state.var = ThinPipelineFold.initialState) :
    StackIndexEmbedding.mountedReturn thinPipelineFoldSlots (thinPipelineRecordTag .collect) thinPipelineChooseEntry
      (thinPipelineTapes low (fun _ => []) original.reverse []) state =
    thinPipelineCfg (some next) (thinPipelineTapes low state.stk original.reverse []) := by
  change (⟨((thinPipelineRecordTag .collect).returningConfiguration thinPipelineChooseEntry state).l,
    thinPipelineRecord state.var,StackIndexEmbedding.tapesAt thinPipelineFoldSlots (fun i => (state.stk i).map id)
      (thinPipelineTapes low (fun _ => []) original.reverse [])⟩ : ThinPipelineHost.Cfg) = _
  rw [label,initial,thinPipelineFoldMount]
  rfl

private noncomputable def thinPipelineFoldRun {n : ℕ} (low : Fin 76 → ThinPipelineWord)
    (replies : List (SteinerThinServiceReply n)) (original carry : ThinPipelineWord) :
    let first := steinerUnaryThinReplyFoldReady (encodeSteinerUnaryThinReplyRecords replies) [] [] carry
    let last := steinerUnaryThinReplyFoldHalted (encodeSteinerUnaryThinReplyFoldArcs
      (steinerThinReplyFoldRoundedRows replies)) (steinerUnaryThinReplyFoldMarkers replies) carry
    ThinPipelineRun (thinPipelineCfg (some thinPipelineCollectEntry) (thinPipelineTapes low first.stk original.reverse []))
      (thinPipelineCfg (some thinPipelineChooseEntry) (thinPipelineTapes low last.stk original.reverse []))
      (steinerUnaryThinReplyFoldReplayTime replies) := by
  intro first last
  have run := steinerUnaryThinReplyFoldReplayMachine_run replies [] [] carry
  simp only [List.append_nil] at run
  change EvalsToInTime ThinPipelineFold.step first (some last) _ at run
  have mounted := StackIndexEmbedding.mountedReturn_run thinPipelineFoldSlots (thinPipelineRecordTag .collect)
    thinPipelineChooseEntry (thinPipelineTapes low (fun _ => []) original.reverse [])
    (base := ThinPipelineFold.m) (host := thinPipelineProgram) (fun _ => rfl) run
  rw [thinPipelineFoldMounted low first thinPipelineCollectEntry original rfl rfl,
    thinPipelineFoldMounted low last thinPipelineChooseEntry original rfl rfl] at mounted
  exact mounted

private def thinPipelineSelectorTapes (low : Fin 76 → ThinPipelineWord) (active : Fin 5 → ThinPipelineWord) :
    ThinPipelineTapes :=
  thinPipelineTapes low ![[],[],active 2,active 0,active 4] (active 1) (active 3)

private theorem thinPipelineChooseMount (low : Fin 76 → ThinPipelineWord) (active : Fin 5 → ThinPipelineWord) :
    StackIndexEmbedding.tapesAt thinPipelineChooseSlots (fun i => (active i).map id)
      (thinPipelineTapes low (fun _ => []) [] []) = thinPipelineSelectorTapes low active := by
  simp only [List.map_id]
  funext port
  refine Fin.addCases (m := 76) (n := 7) ?_ ?_ port
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinPipelineTapes,thinPipelineSelectorTapes,Fin.addCases_left]
    · intro j same
      have value := congrArg Fin.val same
      have within := i.isLt
      have high : ∀ p : Fin 5, 78 ≤ (thinPipelineChooseSlots p).val := by decide
      have large := high j
      change (thinPipelineChooseSlots j).val=i.val at value
      omega
  · intro i
    fin_cases i
    · exact StackIndexEmbedding.tapesAt_extra _ _ _ (by decide)
    · exact StackIndexEmbedding.tapesAt_extra _ _ _ (by decide)
    · exact StackIndexEmbedding.tapesAt_image thinPipelineChooseSlots active _ 2
    · exact StackIndexEmbedding.tapesAt_image thinPipelineChooseSlots active _ 0
    · exact StackIndexEmbedding.tapesAt_image thinPipelineChooseSlots active _ 4
    · exact StackIndexEmbedding.tapesAt_image thinPipelineChooseSlots active _ 1
    · exact StackIndexEmbedding.tapesAt_image thinPipelineChooseSlots active _ 3

private theorem thinPipelineChooseMounted (low : Fin 76 → ThinPipelineWord) (state : ThinPipelineChoose.Cfg)
    (next : ThinPipelineLabel)
    (label : ((thinPipelineRecordTag .choose).returningConfiguration .finish state).l = some next)
    (initial : state.var = ThinPipelineChoose.initialState) :
    StackIndexEmbedding.mountedReturn thinPipelineChooseSlots (thinPipelineRecordTag .choose) .finish
      (thinPipelineTapes low (fun _ => []) [] []) state =
    thinPipelineCfg (some next) (thinPipelineSelectorTapes low state.stk) := by
  change (⟨((thinPipelineRecordTag .choose).returningConfiguration .finish state).l,
    thinPipelineRecord state.var,StackIndexEmbedding.tapesAt thinPipelineChooseSlots (fun i => (state.stk i).map id)
      (thinPipelineTapes low (fun _ => []) [] [])⟩ : ThinPipelineHost.Cfg) = _
  rw [label,initial,thinPipelineChooseMount]
  rfl

private noncomputable def thinPipelineChooseRun (low : Fin 76 → ThinPipelineWord)
    (misses original rounded carry : ThinPipelineWord) :
    let first := steinerUnaryThinReplyChooseGraphStart misses original rounded carry
    let last := steinerUnaryThinReplyChooseGraphHalted misses original rounded carry
    ThinPipelineRun (thinPipelineCfg (some thinPipelineChooseEntry) (thinPipelineSelectorTapes low first.stk))
      (thinPipelineCfg (some .finish) (thinPipelineSelectorTapes low last.stk))
      (steinerUnaryThinReplyChooseGraphTime misses original rounded) := by
  intro first last
  have run := steinerUnaryThinReplyChooseGraphMachine_run misses original rounded carry
  change EvalsToInTime ThinPipelineChoose.step first (some last) _ at run
  have mounted := StackIndexEmbedding.mountedReturn_run thinPipelineChooseSlots (thinPipelineRecordTag .choose) .finish
    (thinPipelineTapes low (fun _ => []) [] []) (base := ThinPipelineChoose.m) (host := thinPipelineProgram)
    (fun _ => rfl) run
  rw [thinPipelineChooseMounted low first thinPipelineChooseEntry rfl rfl,
    thinPipelineChooseMounted low last .finish rfl rfl] at mounted
  exact mounted

/-- The selected graph, final fractional table, markers and independent carry remain available. -/
def steinerUnaryThinPreparedPipelineHalted (table original selected markers carry : ThinPipelineWord) :
    ThinPipelineHost.Cfg :=
  thinPipelineCfg none
    (thinPipelineTapes (haltList ThinPipelineTrace table).stk
      (steinerUnaryThinReplyFoldHalted selected markers carry).stk original.reverse [])

private noncomputable def thinPipelineExecution {n : ℕ}
    (frame table original carry : ThinPipelineWord) (replies : List (SteinerThinServiceReply n))
    (time : ℕ) (native : TM2OutputsInTime ThinPipelineTrace frame
      (some (encodeSteinerUnaryThinReplyRecords replies++Sum.inl ()::table)) time) :
    let archive := encodeSteinerUnaryThinReplyRecords replies
    let markers := steinerUnaryThinReplyFoldMarkers replies
    let rounded := encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies)
    let selected := if markers.isEmpty then rounded else original
    ThinPipelineRun (steinerUnaryThinPreparedPipelineStart frame original carry)
      (steinerUnaryThinPreparedPipelineHalted table original selected markers carry)
      (time+(2*archive.length+2)+steinerUnaryThinReplyFoldReplayTime replies+
        steinerUnaryThinReplyChooseGraphTime markers original rounded+1) := by
  intro archive markers rounded selected
  let output := archive++Sum.inl ()::table
  let low := (haltList ThinPipelineTrace table).stk
  let prior := thinPipelineTapes (haltList ThinPipelineTrace output).stk
    (fun i => if i=4 then carry else []) original.reverse []
  have read := thinPipelineTraceRun frame output original carry time native
  have move := thinPipelineMoveRun prior archive table rfl rfl rfl (thinPipelineArchiveSafe replies)
  change ThinPipelineRun (thinPipelineCfg (some .readArchive) prior)
    (thinPipelineCfg (some thinPipelineCollectEntry)
      (thinPipelineArchives
        (thinPipelineTapes (haltList ThinPipelineTrace (archive++Sum.inl ()::table)).stk
          (fun i => if i=4 then carry else []) original.reverse []) archive table))
    (2*archive.length+2) at move
  rw [thinPipelineMoveChart] at move
  have collect := thinPipelineFoldRun low replies original carry
  have choose := thinPipelineChooseRun low markers original rounded carry
  have together := thinPipelineThen (thinPipelineThen (thinPipelineThen read move) collect) choose
  have finish : ThinPipelineRun
      (thinPipelineCfg (some .finish)
        (thinPipelineSelectorTapes low (steinerUnaryThinReplyChooseGraphHalted markers original rounded carry).stk))
      (steinerUnaryThinPreparedPipelineHalted table original selected markers carry) 1 := by
    exact ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinPipelineThen together finish

/-- This transition bound includes the archive moves, collector and exact whole-graph fallback. -/
noncomputable def steinerUnaryThinPreparedPipelineClock : Polynomial ℕ :=
  let writes := steinerFinTM2PushBound ThinPipelineTrace
  let collect := steinerFinTM2PushBound ThinPipelineFold
  Polynomial.C (1+(4+2*collect)*writes)*steinerUnaryThinTraceMachine_polytime.time+
    Polynomial.C (6+2*collect)*Polynomial.X+Polynomial.C (collect+8)

private theorem thinPipelineChoiceTime_le (markers original rounded : ThinPipelineWord) :
    steinerUnaryThinReplyChooseGraphTime markers original rounded ≤ rounded.length+2*original.length+4 := by
  unfold steinerUnaryThinReplyChooseGraphTime
  split <;> omega

/-- The connected prepared pipeline is polynomial in the supplied trace frame and fallback word. -/
noncomputable def steinerUnaryThinPreparedPipeline_run {n : ℕ}
    (frame table original carry : ThinPipelineWord) (replies : List (SteinerThinServiceReply n))
    (native : TM2OutputsInTime ThinPipelineTrace frame
      (some (encodeSteinerUnaryThinReplyRecords replies++Sum.inl ()::table))
      (steinerUnaryThinTraceMachine_polytime.time.eval frame.length)) :
    let markers := steinerUnaryThinReplyFoldMarkers replies
    let rounded := encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies)
    let selected := if markers.isEmpty then rounded else original
    ThinPipelineRun (steinerUnaryThinPreparedPipelineStart frame original carry)
      (steinerUnaryThinPreparedPipelineHalted table original selected markers carry)
      (steinerUnaryThinPreparedPipelineClock.eval (frame.length+original.length)) := by
  intro markers rounded selected
  let archive := encodeSteinerUnaryThinReplyRecords replies
  let trace := steinerUnaryThinTraceMachine_polytime.time
  let time := trace.eval (frame.length+original.length)
  let writes := steinerFinTM2PushBound ThinPipelineTrace
  let foldWrites := steinerFinTM2PushBound ThinPipelineFold
  have time_monotone : trace.eval frame.length ≤ time := by
    change trace.eval frame.length ≤ trace.eval (frame.length+original.length)
    rw [steinerUnaryThinTraceTime_eval,steinerUnaryThinTraceTime_eval]
    exact steinerUnaryThinTraceTime_mono (Nat.le_add_right _ _)
  have output := steinerFinTM2OutputLength_le ThinPipelineTrace native
  have archiveSize : archive.length ≤ frame.length+writes*time := by
    have bound := output.trans (Nat.add_le_add_left (Nat.mul_le_mul_left writes time_monotone) _)
    simp only [List.length_append,List.length_cons] at bound
    exact (Nat.le_add_right _ _).trans bound
  have foldClock : steinerUnaryThinReplyFoldReplayTime replies ≤ 2*archive.length+1 :=
    steinerUnaryThinReplyFoldReplayTime_bound replies
  have fold := steinerUnaryThinReplyFoldReplayMachine_run replies [] [] carry
  have roundSize := steinerFinTM2FrameLength_le ThinPipelineFold fold 2
  change (rounded++[]).length ≤ 0+foldWrites*steinerUnaryThinReplyFoldReplayTime replies at roundSize
  simp only [List.append_nil,zero_add] at roundSize
  have roundedBound := roundSize.trans (Nat.mul_le_mul_left foldWrites foldClock)
  have chooseBound := thinPipelineChoiceTime_le markers original rounded
  let width := frame.length+original.length
  have capacity : archive.length ≤ width+writes*time := archiveSize.trans
    (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  have archiveCost := Nat.mul_le_mul_left (4+2*foldWrites) capacity
  have originalCost : 2*original.length ≤ 2*width := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have roundCost : rounded.length ≤ (2*foldWrites)*archive.length+foldWrites := calc
    _ ≤ foldWrites*(2*archive.length+1) := roundedBound
    _ = _ := by ring
  have localCost : trace.eval frame.length+(2*archive.length+2)+steinerUnaryThinReplyFoldReplayTime replies+
      steinerUnaryThinReplyChooseGraphTime markers original rounded+1 ≤
        time+(4+2*foldWrites)*archive.length+2*original.length+(foldWrites+8) := by
    rw [Nat.add_mul]
    omega
  have spend : trace.eval frame.length+(2*archive.length+2)+steinerUnaryThinReplyFoldReplayTime replies+
      steinerUnaryThinReplyChooseGraphTime markers original rounded+1 ≤
        steinerUnaryThinPreparedPipelineClock.eval (frame.length+original.length) := by
    simp only [steinerUnaryThinPreparedPipelineClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X]
    change _ ≤ (1+(4+2*foldWrites)*writes)*time+(6+2*foldWrites)*width+(foldWrites+8)
    calc
      _ ≤ time+(4+2*foldWrites)*(width+writes*time)+2*width+(foldWrites+8) := by
        omega
      _ = _ := by ring
  have run := thinPipelineExecution frame table original carry replies (trace.eval frame.length) native
  exact ⟨run.toEvalsTo,run.steps_le_m.trans spend⟩

/-- The prepared pipeline exposes the graph, marker stream, final table and independent carry. -/
theorem steinerUnaryThinPreparedPipelineHalted_tapes (table original selected markers carry : ThinPipelineWord) :
    let out := steinerUnaryThinPreparedPipelineHalted table original selected markers carry
    out.stk 75=table ∧ out.stk 78=selected ∧ out.stk 79=markers ∧
      out.stk 80=carry ∧ out.stk 81=original.reverse := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The end-to-end prepared transition count is polynomial in the original counts and factor bits. -/
noncomputable def steinerUnaryThinPreparedPipelineCountBound (n m p digits : ℕ) : ℕ :=
  steinerUnaryThinPreparedPipelineClock.eval (steinerUnaryThinTraceForFactorLengthBound n m p digits+2*n*m)

private theorem thinPipelineClock_mono : Monotone steinerUnaryThinPreparedPipelineClock.eval := by
  intro first last fits
  change steinerUnaryThinPreparedPipelineClock.eval first ≤ steinerUnaryThinPreparedPipelineClock.eval last
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- The connected native workers return the exact selected graph for arbitrary factors and admitted requests. -/
noncomputable def steinerUnaryThinPreparedPipelineForFactor_run {n : ℕ}
    (G : Arcs (Fin n)) (factor : ℕ) (sample : ThinSample G) (rejections : G → ℕ)
    (requests : List (Fin n × Fin n)) (carry : ThinPipelineWord) :
    let frame := encodeSteinerUnaryThinTraceForFactor G factor sample rejections requests
    let original := encodeSteinerUnaryThinReplyFoldArcs (steinerPresentArcQueries G)
    let replies := steinerUnaryCanonicalThinRepliesForFactor G factor sample rejections requests
    let records := fun i => (sample ((steinerArcIndex G).symm i),rejections ((steinerArcIndex G).symm i))
    let trace := steinerThinNativeTraceFrom (steinerPresentArcQueries G) (steinerAllArcQueries n)
      G.card.bits factor.bits (steinerUnaryThinCacheCanonicalSamples G records) G.card requests
      (steinerUnaryCanonicalThinCells n G.card)
    let selected := encodeSteinerUnaryThinReplyFoldArcs
      (steinerUnaryThinSelectedRowsForFactor G factor sample rejections requests)
    ThinPipelineRun (steinerUnaryThinPreparedPipelineStart frame original carry)
      (steinerUnaryThinPreparedPipelineHalted (steinerUnaryThinLiveTable trace.2) original selected
        (steinerUnaryThinReplyFoldMarkers replies) carry)
      (steinerUnaryThinPreparedPipelineCountBound n G.card requests.length factor.bits.length) := by
  intro frame original replies records trace selected
  let marks := steinerUnaryThinReplyFoldMarkers replies
  let rounded := encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies)
  have child :
      TM2OutputsInTime ThinPipelineTrace frame
        (some (encodeSteinerUnaryThinReplyRecords replies++Sum.inl ()::steinerUnaryThinLiveTable trace.2))
        (steinerUnaryThinTraceMachine_polytime.time.eval frame.length) := by
    rw [steinerUnaryThinTraceTime_eval]
    exact steinerUnaryThinTraceForFactorMachine_run G factor sample rejections requests
  have run := steinerUnaryThinPreparedPipeline_run frame (steinerUnaryThinLiveTable trace.2)
    original carry replies child
  have pick : (if marks.isEmpty then rounded else original)=selected := by
    change (if marks.isEmpty then rounded else original) =
      encodeSteinerUnaryThinReplyFoldArcs
        (if marks.isEmpty then steinerThinReplyFoldRoundedRows replies else steinerPresentArcQueries G)
    by_cases good : marks.isEmpty
    · rw [ite_eq_left good,ite_eq_left good]
    · rw [ite_eq_right good,ite_eq_right good]
  change ThinPipelineRun (steinerUnaryThinPreparedPipelineStart frame original carry)
    (steinerUnaryThinPreparedPipelineHalted (steinerUnaryThinLiveTable trace.2) original
      (if marks.isEmpty then rounded else original) marks carry) _ at run
  rw [pick] at run
  have frameFits := steinerUnaryThinTraceForFactor_length G factor sample rejections requests
  have originalFits : original.length ≤ 2*n*G.card := by
    have bound := encodeSteinerUnaryCutRowStream_length_le (steinerPresentArcQueries G)
    rw [steinerPresentArcQueries_length] at bound
    simpa only [original,encodeSteinerUnaryThinReplyFoldArcs,List.length_map] using bound
  have clock := thinPipelineClock_mono (Nat.add_le_add frameFits originalFits)
  exact ⟨run.toEvalsTo,run.steps_le_m.trans clock⟩

end OnlineReachabilityPreservers
