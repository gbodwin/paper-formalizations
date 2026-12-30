import OnlineReachabilityPreservers.SteinerUnaryThinLiveSolveMachine

/-! Pass the current arrival's native packet directly to the live fractional and rounded solver. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinServeSymbol := SteinerThinTraceSymbol
private abbrev ThinServeWord := List ThinServeSymbol
private abbrev ThinServeFields := SteinerThinTraceField → List SteinerGraphSeedStartSymbol
private abbrev ThinServeWriter := steinerUnaryThinPacketWriterMachine
private abbrev ThinServeSolver := steinerUnaryThinLiveSolveMachine
private abbrev ThinServePorts := Fin (78+10)
private instance : Fintype ThinServeSymbol := ThinServeSolver.Γk₀Fin
private instance : Fintype ThinServeWriter.Λ := ThinServeWriter.ΛFin
private instance : Fintype ThinServeWriter.σ := ThinServeWriter.σFin
private instance : Fintype ThinServeSolver.Λ := ThinServeSolver.ΛFin
private instance : Fintype ThinServeSolver.σ := ThinServeSolver.σFin

private inductive ThinServeLabel where
  | write (state : ThinServeWriter.Λ)
  | solve (state : ThinServeSolver.Λ)
  | finish
  deriving Fintype

private abbrev ThinServeRegister := ThinServeWriter.σ × ThinServeSolver.σ
private abbrev ThinServeCode := StackMachineTag.Program ThinServePorts ThinServeSymbol ThinServeLabel ThinServeRegister
private def thinServeInitial : ThinServeRegister := (ThinServeWriter.initialState,ThinServeSolver.initialState)
private def thinServeEntry : ThinServeLabel := .solve ThinServeSolver.main

private def thinServeWriterSlots : Fin 11 ↪ ThinServePorts where
  toFun := ![78,79,80,81,82,83,84,85,86,70,87]
  inj' := by
    intro a b same
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def thinServeSolverSlots : Fin 78 ↪ ThinServePorts := Fin.castAddEmb 10

private def thinServeWriterTag : StackMachineTag ThinServeSymbol ThinServeSymbol ThinServeWriter.Λ ThinServeLabel
    ThinServeWriter.σ ThinServeRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (state,ThinServeSolver.initialState)
  readRegister := Prod.fst
  writeLabel := .write
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinServeSolverTag : StackMachineTag ThinServeSymbol ThinServeSymbol ThinServeSolver.Λ ThinServeLabel
    ThinServeSolver.σ ThinServeRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (ThinServeWriter.initialState,state)
  readRegister := Prod.snd
  writeLabel := .solve
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinServeProgram : ThinServeLabel → ThinServeCode
  | .write state => StackIndexEmbedding.statement thinServeWriterSlots
    (thinServeWriterTag.returningStatement thinServeEntry (ThinServeWriter.m state))
  | .solve state => StackIndexEmbedding.statement thinServeSolverSlots
    (thinServeSolverTag.returningStatement .finish (ThinServeSolver.m state))
  | .finish => load (fun _ => thinServeInitial) halt

/-- Alias the packet output tape with the live solver's input tape. -/
abbrev steinerUnaryThinPacketServeMachine : FinTM2 where
  K := ThinServePorts
  k₀ := 78
  k₁ := 77
  Γ _ := ThinServeSymbol
  Λ := ThinServeLabel
  σ := ThinServeRegister
  main := .write ThinServeWriter.main
  initialState := thinServeInitial
  m := thinServeProgram

private abbrev ThinServeHost := steinerUnaryThinPacketServeMachine
private def thinServeHighIndex (i : Fin 10) : Fin 11 := if i=9 then 10 else i.castSucc
private def thinServeHigh (tapes : Fin 11 → ThinServeWord) : Fin 10 → ThinServeWord := tapes ∘ thinServeHighIndex
private def thinServeArchive (fields : ThinServeFields) (port : Fin 10) : ThinServeWord :=
  match port.val with
  | 0 => (fields .source).reverse.map Sum.inr
  | 1 => (fields .target).reverse.map Sum.inr
  | 2 => (fields .dimension).reverse.map Sum.inr
  | 3 => (fields .supply).reverse.map Sum.inr
  | 4 => (fields .arcs).reverse.map Sum.inr
  | 5 => (fields .tableKeys).reverse.map Sum.inr
  | 6 => (fields .ceiling).reverse.map Sum.inr
  | 7 => (fields .factor).reverse.map Sum.inr
  | 8 => (fields .samples).reverse.map Sum.inr
  | _ => []
private def thinServeTableContext (table records : ThinServeWord) : ThinServePorts → ThinServeWord :=
  Fin.addCases (steinerUnaryThinLiveSolveStart [] table records).stk (fun _ => [])
private def thinServePassive (fields : ThinServeFields) : ThinServePorts → ThinServeWord :=
  Fin.addCases (fun _ => []) (thinServeArchive fields)
private abbrev ThinServeRun (first last : ThinServeHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinServeHost.step first (some last) ticks

/-- A single revealed request shares the stable fields and the live table and record archives. -/
def steinerUnaryThinPacketServeStart (fields : ThinServeFields) (table records : ThinServeWord) : ThinServeHost.Cfg :=
  ⟨some ThinServeHost.main,thinServeInitial,Fin.addCases (steinerUnaryThinLiveSolveStart [] table records).stk (thinServeArchive fields)⟩

/-- Retain the exact fields for the reveal interface, along with the advanced state. -/
def steinerUnaryThinPacketServeHalted (fields : ThinServeFields) (table records : ThinServeWord) : ThinServeHost.Cfg :=
  ⟨none,thinServeInitial,Fin.addCases (steinerUnaryThinLiveSolveHalted table records).stk (thinServeArchive fields)⟩

private def thinServeThen {first middle last : ThinServeHost.Cfg} {x y : ℕ}
    (before : ThinServeRun first middle x) (after : ThinServeRun middle last y) : ThinServeRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinServeHighSlots (i : Fin 10) :
    thinServeWriterSlots (thinServeHighIndex i)=Fin.natAdd 78 i := by
  fin_cases i <;> rfl

private theorem thinServeWriterOutside (i : Fin 78) (away : i≠70) (child : Fin 11) :
    thinServeWriterSlots child≠i.castAdd 10 := by
  intro same
  have values := congrArg Fin.val same
  have below := i.isLt
  have notOutput : i.val≠70 := fun equal => away (Fin.ext equal)
  have address : (thinServeWriterSlots child).val = if child.val=9 then 70 else if child.val=10 then 87 else 78+child.val := by
    fin_cases child <;> rfl
  change (thinServeWriterSlots child).val=i.val at values
  rw [address] at values
  split_ifs at values <;> omega

private noncomputable def thinServeWriterMounted (table records : ThinServeWord) (state : ThinServeWriter.Cfg) : ThinServeHost.Cfg :=
  StackIndexEmbedding.mountedReturn thinServeWriterSlots thinServeWriterTag thinServeEntry (thinServeTableContext table records) state

private theorem thinServeWriterMounted_tapes (table records : ThinServeWord) (state : ThinServeWriter.Cfg) :
    (thinServeWriterMounted table records state).stk=
      Fin.addCases (steinerUnaryThinLiveSolveStart (state.stk 9) table records).stk (thinServeHigh state.stk) := by
  change StackIndexEmbedding.tapesAt thinServeWriterSlots (fun i => (state.stk i).map id) (thinServeTableContext table records)=_
  simp only [List.map_id]
  funext port
  refine Fin.addCases ?_ ?_ port
  · intro i
    rw [Fin.addCases_left,steinerUnaryThinLiveSolveStart_stk]
    by_cases output : i=70
    · subst i
      change StackIndexEmbedding.tapesAt thinServeWriterSlots state.stk (thinServeTableContext table records) (thinServeWriterSlots 9)=_
      rw [StackIndexEmbedding.tapesAt_image]
      rfl
    · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (thinServeWriterOutside i output)]
      simp only [thinServeTableContext,Fin.addCases_left,steinerUnaryThinLiveSolveStart_stk,output,ite_false]
  · intro i
    rw [Fin.addCases_right,← thinServeHighSlots i,StackIndexEmbedding.tapesAt_image]
    rfl

private noncomputable def thinServeSolverMounted (fields : ThinServeFields) (state : ThinServeSolver.Cfg) : ThinServeHost.Cfg :=
  StackIndexEmbedding.mountedReturn thinServeSolverSlots thinServeSolverTag .finish (thinServePassive fields) state

private theorem thinServeSolverMounted_tapes (fields : ThinServeFields) (state : ThinServeSolver.Cfg) :
    (thinServeSolverMounted fields state).stk=Fin.addCases state.stk (thinServeArchive fields) := by
  change StackIndexEmbedding.tapesAt thinServeSolverSlots (fun i => (state.stk i).map id) (thinServePassive fields)=_
  simp only [List.map_id]
  funext port
  refine Fin.addCases ?_ ?_ port
  · intro i
    rw [Fin.addCases_left]
    change StackIndexEmbedding.tapesAt thinServeSolverSlots state.stk (thinServePassive fields) (thinServeSolverSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
  · intro i
    rw [Fin.addCases_right,StackIndexEmbedding.tapesAt_extra]
    · simp only [thinServePassive,Fin.addCases_right]
    · intro child same
      have pos := child.isLt
      have values := congrArg Fin.val same
      change child.val=78+i.val at values
      omega

private theorem thinServeWriterHighStart (fields : ThinServeFields) :
    thinServeHigh (steinerUnaryThinPacketWriterStart fields []).stk=thinServeArchive fields := by
  rw [steinerUnaryThinPacketWriterStart_stk]
  funext port
  fin_cases port <;> rfl

private theorem thinServeWriterHighFixed (fields : ThinServeFields) (word : ThinServeWord) :
    thinServeHigh (steinerUnaryThinPacketWriterHalted fields word).stk=thinServeArchive fields := by
  rw [← thinServeWriterHighStart]
  funext port
  change (steinerUnaryThinPacketWriterHalted fields word).stk (thinServeHighIndex port)=
    (steinerUnaryThinPacketWriterStart fields []).stk (thinServeHighIndex port)
  apply steinerUnaryThinPacketWriterPreserves_stk
  fin_cases port <;> decide

private noncomputable def thinServeWriteRun (fields : ThinServeFields) (table records : ThinServeWord) :
    let packet := steinerUnaryThinPacketWriterAnswer fields
    ThinServeRun (steinerUnaryThinPacketServeStart fields table records)
      (thinServeSolverMounted fields (steinerUnaryThinLiveSolveStart packet table records))
      (steinerUnaryThinPacketWriterTime fields) := by
  intro packet
  let first := steinerUnaryThinPacketWriterStart fields []
  let last := steinerUnaryThinPacketWriterHalted fields packet
  have child := steinerUnaryThinPacketWriterMachine_run fields []
  rw [List.append_nil] at child
  have translated := StackIndexEmbedding.mountedReturn_run thinServeWriterSlots thinServeWriterTag thinServeEntry
    (thinServeTableContext table records) (base := ThinServeWriter.m) (host := thinServeProgram) (fun _ => rfl) child
  change ThinServeRun (thinServeWriterMounted table records first) (thinServeWriterMounted table records last) _ at translated
  have opened : thinServeWriterMounted table records first=steinerUnaryThinPacketServeStart fields table records := by
    have tapes := thinServeWriterMounted_tapes table records first
    rw [show first.stk 9=[] from steinerUnaryThinPacketWriterStart_output fields []] at tapes
    change (thinServeWriterMounted table records first).stk=Fin.addCases (motive := fun _ : ThinServePorts => ThinServeWord)
      (steinerUnaryThinLiveSolveStart [] table records).stk
      (thinServeHigh (steinerUnaryThinPacketWriterStart fields []).stk) at tapes
    rw [thinServeWriterHighStart] at tapes
    change (thinServeWriterMounted table records first).stk=(steinerUnaryThinPacketServeStart fields table records).stk at tapes
    exact congrArg (TM2.Cfg.mk (some ThinServeHost.main) thinServeInitial) tapes
  have handoff : thinServeWriterMounted table records last=thinServeSolverMounted fields (steinerUnaryThinLiveSolveStart packet table records) := by
    have tapes := thinServeWriterMounted_tapes table records last
    rw [thinServeWriterHighFixed] at tapes
    rw [show last.stk 9=packet from steinerUnaryThinPacketWriterHalted_output fields packet] at tapes
    have target := thinServeSolverMounted_tapes fields (steinerUnaryThinLiveSolveStart packet table records)
    change (thinServeWriterMounted table records last).stk=Fin.addCases (steinerUnaryThinLiveSolveStart packet table records).stk
      (thinServeArchive fields) at tapes
    exact congrArg (TM2.Cfg.mk (some thinServeEntry) thinServeInitial) (tapes.trans target.symm)
  rw [opened,handoff] at translated
  exact translated

private noncomputable def thinServeClose (fields : ThinServeFields) (table records : ThinServeWord) :
    ThinServeRun (thinServeSolverMounted fields (steinerUnaryThinLiveSolveHalted table records))
      (steinerUnaryThinPacketServeHalted fields table records) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have frame := thinServeSolverMounted_tapes fields (steinerUnaryThinLiveSolveHalted table records)
  change some (⟨none,thinServeInitial,(thinServeSolverMounted fields (steinerUnaryThinLiveSolveHalted table records)).stk⟩ : ThinServeHost.Cfg)=_
  rw [frame]
  rfl

/-- Prepare and serve a single revealed request using the table already held from prior requests. -/
noncomputable def steinerUnaryThinPacketServeMachine_run {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ)
    (saved : ThinServeWord) :
    let fields := steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply
    let table := steinerUnaryThinLiveTable cells
    let packet := steinerUnaryThinPacketWriterAnswer fields
    let updated := steinerThinLoadStep arcs keys cells ceiling demand supply
    let ending := steinerUnaryThinLiveTable updated.1
    let record := steinerUnaryThinLiveRecord samples factor updated demand
    ThinServeRun (steinerUnaryThinPacketServeStart fields table.reverse saved)
      (steinerUnaryThinPacketServeHalted fields ending.reverse (record.reverse++saved))
      (steinerUnaryThinPacketWriterTime fields+steinerUnaryThinLiveSolveTime (table.length+packet.length+1)+1) := by
  intro fields table packet updated ending record
  have prepare := thinServeWriteRun fields table.reverse saved
  have child := steinerUnaryThinLiveSolveMachine_run arcs keys cells ceiling factor samples demand supply saved
  have solve := StackIndexEmbedding.mountedReturn_run thinServeSolverSlots thinServeSolverTag .finish (thinServePassive fields)
    (base := ThinServeSolver.m) (host := thinServeProgram) (fun _ => rfl) child
  change ThinServeRun (thinServeSolverMounted fields (steinerUnaryThinLiveSolveStart packet table.reverse saved))
    (thinServeSolverMounted fields (steinerUnaryThinLiveSolveHalted ending.reverse (record.reverse++saved))) _ at solve
  exact thinServeThen (thinServeThen prepare solve) (thinServeClose fields ending.reverse (record.reverse++saved))

/-- The two per-reveal archives can be empty while the shared graph and seed fields persist. -/
def steinerThinTraceFieldsWithoutEndpoints (fields : ThinServeFields) : ThinServeFields
  | .source | .target => []
  | field => fields field

private theorem thinServeUpperUpdate (lower : Fin 78 → ThinServeWord) (upper : Fin 10 → ThinServeWord)
    (port : Fin 10) (word : ThinServeWord) :
    Function.update (Fin.addCases (motive := fun _ : ThinServePorts => ThinServeWord) lower upper) (port.natAdd 78) word=
      Fin.addCases lower (Function.update upper port word) := by
  funext slot
  refine Fin.addCases ?_ ?_ slot
  · intro low
    have apart : low.castAdd 10≠port.natAdd 78 := by
      intro equal
      have valEq := congrArg Fin.val equal
      change low.val=78+port.val at valEq
      omega
    simp only [Function.update_of_ne apart,Fin.addCases_left]
  · intro high
    have agree : high.natAdd 78=port.natAdd 78 ↔ high=port := by
      constructor
      · intro equal
        have values := congrArg Fin.val equal
        change 78+high.val=78+port.val at values
        exact Fin.ext (Nat.add_left_cancel values)
      · exact congrArg (Fin.natAdd 78)
    simp only [Function.update_apply,Fin.addCases_right,agree]

private theorem thinServeArchiveOnlyEndpoints (fields next : ThinServeFields)
    (same : ∀ field, field≠.source → field≠.target → fields field=next field) :
    Function.update (Function.update (thinServeArchive fields) 0 ((next .source).reverse.map Sum.inr))
      1 ((next .target).reverse.map Sum.inr)=thinServeArchive next := by
  funext high
  by_cases sourcePort : high=0
  · subst high
    rw [Function.update_of_ne (by decide : (0 : Fin 10)≠1),Function.update_self]
    rfl
  by_cases targetPort : high=1
  · subst high
    rw [Function.update_self]
    rfl
  rw [Function.update_of_ne targetPort,Function.update_of_ne sourcePort]
  have atLeastTwo : 2≤high.val := by
    have one : high.val≠1 := fun h => targetPort (Fin.ext h)
    have zero : high.val≠0 := fun h => sourcePort (Fin.ext h)
    omega
  have range : high.val=2 ∨ high.val=3 ∨ high.val=4 ∨ high.val=5 ∨ high.val=6 ∨ high.val=7 ∨ high.val=8 ∨ high.val=9 := by omega
  rcases range with h|h|h|h|h|h|h|h
  · simp only [thinServeArchive,h,same .dimension (by decide) (by decide)]
  · simp only [thinServeArchive,h,same .supply (by decide) (by decide)]
  · simp only [thinServeArchive,h,same .arcs (by decide) (by decide)]
  · simp only [thinServeArchive,h,same .tableKeys (by decide) (by decide)]
  · simp only [thinServeArchive,h,same .ceiling (by decide) (by decide)]
  · simp only [thinServeArchive,h,same .factor (by decide) (by decide)]
  · simp only [thinServeArchive,h,same .samples (by decide) (by decide)]
  · simp only [thinServeArchive,h]

private theorem thinServeArchiveEndpoints (lower : Fin 78 → ThinServeWord) (fields next : ThinServeFields)
    (same : ∀ field, field≠.source → field≠.target → fields field=next field) :
    Function.update (Function.update (Fin.addCases (motive := fun _ : ThinServePorts => ThinServeWord) lower (thinServeArchive fields)) 78
      ((next .source).reverse.map Sum.inr)) 79 ((next .target).reverse.map Sum.inr)=
      Fin.addCases lower (thinServeArchive next) := by
  change Function.update (Function.update (Fin.addCases (motive := fun _ : ThinServePorts => ThinServeWord) lower (thinServeArchive fields))
    ((0 : Fin 10).natAdd 78) ((next .source).reverse.map Sum.inr)) ((1 : Fin 10).natAdd 78) ((next .target).reverse.map Sum.inr)=_
  rw [thinServeUpperUpdate,thinServeUpperUpdate,thinServeArchiveOnlyEndpoints fields next same]

/-- The current source and target are the only fields a framing pass has to supply. -/
theorem steinerUnaryThinPacketServeStart_endpoints (fields : ThinServeFields) (table records : ThinServeWord) :
    Function.update (Function.update (steinerUnaryThinPacketServeStart (steinerThinTraceFieldsWithoutEndpoints fields) table records).stk
      78 ((fields .source).reverse.map Sum.inr)) 79 ((fields .target).reverse.map Sum.inr)=
      (steinerUnaryThinPacketServeStart fields table records).stk := by
  apply thinServeArchiveEndpoints
  intro field src tgt
  cases field <;> first | contradiction | rfl

/-- After service, clearing the current endpoint archives returns the same persistent field layout. -/
theorem steinerUnaryThinPacketServeHalted_clearEndpoints (fields : ThinServeFields) (table records : ThinServeWord) :
    Function.update (Function.update (steinerUnaryThinPacketServeHalted fields table records).stk 78 []) 79 []=
      (steinerUnaryThinPacketServeStart (steinerThinTraceFieldsWithoutEndpoints fields) table records).stk := by
  have same : (steinerUnaryThinLiveSolveHalted table records).stk=(steinerUnaryThinLiveSolveStart [] table records).stk := by
    rw [steinerUnaryThinLiveSolveHalted_stk,steinerUnaryThinLiveSolveStart_stk]
    funext i
    by_cases atInput : i=70
    · subst i; rfl
    · simp only [atInput,ite_false]
  change Function.update (Function.update (Fin.addCases (motive := fun _ : ThinServePorts => ThinServeWord)
    (steinerUnaryThinLiveSolveHalted table records).stk (thinServeArchive fields)) 78 []) 79 []=
    Fin.addCases (steinerUnaryThinLiveSolveStart [] table records).stk (thinServeArchive (steinerThinTraceFieldsWithoutEndpoints fields))
  rw [same]
  exact thinServeArchiveEndpoints (steinerUnaryThinLiveSolveStart [] table records).stk fields
    (steinerThinTraceFieldsWithoutEndpoints fields) (by
      intro field src tgt
      cases field <;> first | contradiction | rfl)

/-- The common words, live table, and records occupy distinct tapes at the reveal boundary. -/
theorem steinerUnaryThinPacketServeStart_tapes (fields : ThinServeFields) (table records : ThinServeWord) :
    (steinerUnaryThinPacketServeStart (steinerThinTraceFieldsWithoutEndpoints fields) table records).stk =
      Fin.addCases (fun i : Fin 78 => if i=76 then table else if i=77 then records else [])
        (![ [],[],(fields .dimension).reverse.map Sum.inr,(fields .supply).reverse.map Sum.inr,
          (fields .arcs).reverse.map Sum.inr,(fields .tableKeys).reverse.map Sum.inr,(fields .ceiling).reverse.map Sum.inr,
          (fields .factor).reverse.map Sum.inr,(fields .samples).reverse.map Sum.inr,[] ] : Fin 10 → ThinServeWord) := by
  change Fin.addCases (motive := fun _ : ThinServePorts => ThinServeWord) (steinerUnaryThinLiveSolveStart [] table records).stk
      (thinServeArchive (steinerThinTraceFieldsWithoutEndpoints fields))=_
  rw [steinerUnaryThinLiveSolveStart_stk]
  congr 1
  · funext i
    by_cases packet : i=70
    · subst i
      rfl
    · simp only [packet,ite_false]
  · funext i
    fin_cases i <;> rfl

end OnlineReachabilityPreservers
