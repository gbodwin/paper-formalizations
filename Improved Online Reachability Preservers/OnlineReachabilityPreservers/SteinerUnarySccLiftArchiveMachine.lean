import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnarySccLiftChoice

/-! Prepare a reusable chronological stream from the preserved SCC crossing archive. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccLiftArchiveArc (n : ℕ) := Fin n × Fin n
private abbrev SccLiftArchiveRecord (n : ℕ) := SccLiftArchiveArc n × SccLiftArchiveArc n
private abbrev SccLiftArchiveSymbol := SteinerGraphSeedStartSymbol
private abbrev SccLiftArchiveWord := List SccLiftArchiveSymbol

/-- Scanning the chronological records finds the same least representative. -/
theorem steinerUnarySccLiftRepresentative_forward_fold {n : ℕ} (key : SccLiftArchiveArc n)
    (records : List (SccLiftArchiveRecord n)) :
    records.foldl (fun previous row => steinerUnarySccLiftChoose key row previous) none =
      steinerUnarySccLiftRepresentative key records := by
  have same : steinerUnarySccLiftCandidates key records.reverse = steinerUnarySccLiftCandidates key records := by
    ext arc
    simp only [steinerUnarySccLiftCandidates,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq,
      List.mem_reverse]
  have reversed := steinerUnarySccLiftRepresentative_reverse_fold key records.reverse
  rw [List.reverse_reverse] at reversed
  simpa only [steinerUnarySccLiftRepresentative,same] using reversed

/-- The crossing archive from native condensation is the reverse of the full encoded record word. -/
def encodeSteinerUnarySccLiftArchive {n : ℕ} (records : List (SccLiftArchiveRecord n)) : SccLiftArchiveWord :=
  (encodeSteinerUnarySccProjectionRecords records).reverse

private instance : DecidableEq SccLiftArchiveSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccLiftArchiveSymbol := steinerUnarySccCondensationMachine.Γk₀Fin

private inductive SccLiftArchiveLabel where
  | prepare | scan | restore
  deriving DecidableEq

private instance : Fintype SccLiftArchiveLabel where
  elems := {.prepare,.scan,.restore}
  complete label := by cases label <;> decide

private abbrev SccLiftArchiveRegister := Option SccLiftArchiveSymbol
private abbrev SccLiftArchiveCode :=
  StackMachineTag.Program (Fin 3) SccLiftArchiveSymbol SccLiftArchiveLabel SccLiftArchiveRegister

private def sccLiftArchiveCopy : StackWordCopy (Fin 3) SccLiftArchiveSymbol SccLiftArchiveLabel SccLiftArchiveRegister where
  source := 0
  scratch := 2
  destination := 1
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .scan
  restore := .restore
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def sccLiftArchiveProgram : SccLiftArchiveLabel → SccLiftArchiveCode
  | .prepare => push 1 (fun _ => steinerGraphSeedEarlyDivider) (goto fun _ => .scan)
  | .scan => sccLiftArchiveCopy.scanCode
  | .restore => sccLiftArchiveCopy.restorePart.code

/-- Copy the reverse archive into chronological order with a terminal divider. -/
abbrev steinerUnarySccLiftArchiveMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ _ := SccLiftArchiveSymbol
  Λ := SccLiftArchiveLabel
  σ := SccLiftArchiveRegister
  main := .prepare
  initialState := none
  m := sccLiftArchiveProgram

private abbrev SccLiftArchiveHost := steinerUnarySccLiftArchiveMachine
private abbrev SccLiftArchiveTapes := Fin 3 → SccLiftArchiveWord
private def sccLiftArchiveTapes (archive stream : SccLiftArchiveWord) : SccLiftArchiveTapes := ![archive,stream,[]]
private def sccLiftArchiveCfg (label : Option SccLiftArchiveLabel) (archive stream : SccLiftArchiveWord) :
    SccLiftArchiveHost.Cfg :=
  ⟨label,none,sccLiftArchiveTapes archive stream⟩

/-- Retain the initial archive and return the chronological stream on tape one. -/
def steinerUnarySccLiftArchiveHalted {n : ℕ} (records : List (SccLiftArchiveRecord n)) :
    steinerUnarySccLiftArchiveMachine.Cfg :=
  sccLiftArchiveCfg none (encodeSteinerUnarySccLiftArchive records) (encodeSteinerUnarySccCrossingStream records [])

private theorem sccLiftArchiveSetStream (archive stream word : SccLiftArchiveWord) :
    Function.update (sccLiftArchiveTapes archive stream) 1 word = sccLiftArchiveTapes archive word := by
  funext i
  fin_cases i <;> rfl

private abbrev SccLiftArchiveRun (first last : SccLiftArchiveHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccLiftArchiveHost.step first (some last) ticks

/-- One setup transition followed by two scans and their terminating transitions. -/
noncomputable def steinerUnarySccLiftArchiveClock : Polynomial ℕ :=
  Polynomial.C 2*Polynomial.X+Polynomial.C 3

/-- Prepare the chronological stream from the complete archive, preserving its original contents. -/
noncomputable def steinerUnarySccLiftArchiveMachine_run {n : ℕ} (records : List (SccLiftArchiveRecord n)) :
    let input := encodeSteinerUnarySccLiftArchive records
    SccLiftArchiveRun (initList steinerUnarySccLiftArchiveMachine input)
      (steinerUnarySccLiftArchiveHalted records) (steinerUnarySccLiftArchiveClock.eval input.length) := by
  intro input
  let boundary := [steinerGraphSeedEarlyDivider]
  let ready := sccLiftArchiveCfg (some .scan) input boundary
  have start : initList SccLiftArchiveHost input = sccLiftArchiveCfg (some .prepare) input [] := by
    apply congrArg (fun tapes : SccLiftArchiveTapes => (⟨some .prepare,none,tapes⟩ : SccLiftArchiveHost.Cfg))
    funext i
    fin_cases i <;> rfl
  have prepare : SccLiftArchiveRun (initList SccLiftArchiveHost input) ready 1 := by
    rw [start]
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some .scan,none,Function.update (sccLiftArchiveTapes input []) 1 boundary⟩ : SccLiftArchiveHost.Cfg) =
      some ready
    rw [sccLiftArchiveSetStream]
    rfl
  have copied := sccLiftArchiveCopy.run (host := sccLiftArchiveProgram) rfl rfl input
    (sccLiftArchiveTapes input boundary) rfl rfl
  change SccLiftArchiveRun ready
    ⟨none,none,Function.update (sccLiftArchiveTapes input boundary) 1 (input.reverse++boundary)⟩
    (2*input.length+2) at copied
  have ordered : input.reverse++boundary = encodeSteinerUnarySccCrossingStream records [] := by
    simp only [input,boundary,encodeSteinerUnarySccLiftArchive,encodeSteinerUnarySccCrossingStream,
      List.reverse_reverse]
    rfl
  rw [ordered,sccLiftArchiveSetStream] at copied
  have run := EvalsToInTime.trans _ _ _ _ _ _ prepare copied
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp [steinerUnarySccLiftArchiveClock,Polynomial.eval_add,Polynomial.eval_mul]

end OnlineReachabilityPreservers
