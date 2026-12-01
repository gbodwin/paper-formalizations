import OnlineReachabilityPreservers.SteinerUnarySccLiftScanMachine

/-! Find one exact original representative while keeping the complete SCC crossing archive. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccLiftArchiveQueryArc (n : ℕ) := Fin n × Fin n
private abbrev SccLiftArchiveQueryRecord (n : ℕ) := SccLiftArchiveQueryArc n × SccLiftArchiveQueryArc n
private abbrev SccLiftArchiveQuerySymbol := SteinerGraphSeedStartSymbol
private abbrev SccLiftArchiveQueryWord := List SccLiftArchiveQuerySymbol
private abbrev SccLiftArchiveQueryCopy := steinerUnarySccLiftArchiveMachine
private abbrev SccLiftArchiveQueryScan := steinerUnarySccLiftScanMachine

private instance : Fintype SccLiftArchiveQuerySymbol := SccLiftArchiveQueryCopy.Γk₀Fin
private instance : Fintype SccLiftArchiveQueryCopy.Λ := SccLiftArchiveQueryCopy.ΛFin
private instance : Fintype SccLiftArchiveQueryCopy.σ := SccLiftArchiveQueryCopy.σFin
private instance : Fintype SccLiftArchiveQueryScan.Λ := SccLiftArchiveQueryScan.ΛFin
private instance : Fintype SccLiftArchiveQueryScan.σ := SccLiftArchiveQueryScan.σFin

private inductive SccLiftArchiveQueryLabel where
  | copy (state : SccLiftArchiveQueryCopy.Λ)
  | scan (state : SccLiftArchiveQueryScan.Λ)
  | finish
  deriving Fintype

private abbrev SccLiftArchiveQueryRegister := SccLiftArchiveQueryCopy.σ × SccLiftArchiveQueryScan.σ
private abbrev SccLiftArchiveQueryCode :=
  StackMachineTag.Program (Fin 18) SccLiftArchiveQuerySymbol SccLiftArchiveQueryLabel SccLiftArchiveQueryRegister
private def sccLiftArchiveQueryInitial : SccLiftArchiveQueryRegister :=
  (SccLiftArchiveQueryCopy.initialState,SccLiftArchiveQueryScan.initialState)

private def sccLiftArchiveQueryCopySlots : Fin 3 ↪ Fin 18 where
  toFun := ![17,0,2]
  inj' := by
    intro a b equal
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def sccLiftArchiveQueryScanSlots : Fin 17 ↪ Fin 18 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 18 → ℕ) equal)

private def sccLiftArchiveQueryCopyTag : StackMachineTag SccLiftArchiveQuerySymbol SccLiftArchiveQuerySymbol
    SccLiftArchiveQueryCopy.Λ SccLiftArchiveQueryLabel SccLiftArchiveQueryCopy.σ SccLiftArchiveQueryRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,SccLiftArchiveQueryScan.initialState)
  readRegister := Prod.fst
  writeLabel := .copy
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftArchiveQueryScanTag : StackMachineTag SccLiftArchiveQuerySymbol SccLiftArchiveQuerySymbol
    SccLiftArchiveQueryScan.Λ SccLiftArchiveQueryLabel SccLiftArchiveQueryScan.σ SccLiftArchiveQueryRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (SccLiftArchiveQueryCopy.initialState,r)
  readRegister := Prod.snd
  writeLabel := .scan
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftArchiveQueryProgram : SccLiftArchiveQueryLabel → SccLiftArchiveQueryCode
  | .copy state => StackIndexEmbedding.statement sccLiftArchiveQueryCopySlots <|
      sccLiftArchiveQueryCopyTag.returningStatement (.scan SccLiftArchiveQueryScan.main) (SccLiftArchiveQueryCopy.m state)
  | .scan state => StackIndexEmbedding.statement sccLiftArchiveQueryScanSlots <|
      sccLiftArchiveQueryScanTag.returningStatement .finish (SccLiftArchiveQueryScan.m state)
  | .finish => halt

/-- Answer one quotient query using the stored original crossing archive. -/
abbrev steinerUnarySccLiftArchiveQueryMachine : FinTM2 where
  K := Fin 18
  k₀ := 17
  k₁ := 16
  Γ _ := SccLiftArchiveQuerySymbol
  Λ := SccLiftArchiveQueryLabel
  σ := SccLiftArchiveQueryRegister
  main := .copy SccLiftArchiveQueryCopy.main
  initialState := sccLiftArchiveQueryInitial
  m := sccLiftArchiveQueryProgram

private abbrev SccLiftArchiveQueryHost := steinerUnarySccLiftArchiveQueryMachine
private abbrev SccLiftArchiveQueryTapes := Fin 18 → SccLiftArchiveQueryWord
private def sccLiftArchiveQueryTapes (stream query best archive : SccLiftArchiveQueryWord) : SccLiftArchiveQueryTapes :=
  fun i => if i=0 then stream else if i=1 then query else if i=16 then best else if i=17 then archive else []
private def sccLiftArchiveQueryCfg (label : Option SccLiftArchiveQueryLabel)
    (stream query best archive : SccLiftArchiveQueryWord) : SccLiftArchiveQueryHost.Cfg :=
  ⟨label,sccLiftArchiveQueryInitial,sccLiftArchiveQueryTapes stream query best archive⟩
private abbrev SccLiftArchiveQueryRun (first last : SccLiftArchiveQueryHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccLiftArchiveQueryHost.step first (some last) ticks

private def sccLiftArchiveQueryWord {n : ℕ} (key : SccLiftArchiveQueryArc n) : SccLiftArchiveQueryWord :=
  (encodeSteinerUnaryCutRowStream [key]).reverse

/-- The reversed query and complete reversed record archive are stored on tapes one and seventeen. -/
def steinerUnarySccLiftArchiveQueryStart (query archive : SccLiftArchiveQueryWord) :
    steinerUnarySccLiftArchiveQueryMachine.Cfg :=
  sccLiftArchiveQueryCfg (some (.copy SccLiftArchiveQueryCopy.main)) [] query [] archive

/-- Return the optional exact original arc while preserving both input archives. -/
def steinerUnarySccLiftArchiveQueryHalted (query best archive : SccLiftArchiveQueryWord) :
    steinerUnarySccLiftArchiveQueryMachine.Cfg :=
  sccLiftArchiveQueryCfg none [] query best archive

private def sccLiftArchiveQueryThen {first middle last : SccLiftArchiveQueryHost.Cfg} {x y : ℕ}
    (before : SccLiftArchiveQueryRun first middle x) (after : SccLiftArchiveQueryRun middle last y) :
    SccLiftArchiveQueryRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccLiftArchiveQueryCopyTapes (stream query archive : SccLiftArchiveQueryWord)
    (live : Fin 3 → SccLiftArchiveQueryWord)
    (shape : ∀ i, live i = sccLiftArchiveQueryTapes stream query [] archive (sccLiftArchiveQueryCopySlots i)) :
    StackIndexEmbedding.tapesAt sccLiftArchiveQueryCopySlots (fun i => (live i).map id)
      (sccLiftArchiveQueryTapes [] query [] []) = sccLiftArchiveQueryTapes stream query [] archive := by
  funext port
  by_cases used : ∃ i, sccLiftArchiveQueryCopySlots i = port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
  · have outside (i : Fin 3) : sccLiftArchiveQueryCopySlots i ≠ port := fun same => used ⟨i,same⟩
    have archiveFree : port ≠ 17 := (outside 0).symm
    have streamFree : port ≠ 0 := (outside 1).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccLiftArchiveQueryTapes,archiveFree,streamFree,ite_false]

private noncomputable def sccLiftArchiveQueryCopyRun {n : ℕ} (rows : List (SccLiftArchiveQueryRecord n))
    (query : SccLiftArchiveQueryWord) :
    let archive := encodeSteinerUnarySccLiftArchive rows
    let stream := encodeSteinerUnarySccCrossingStream rows []
    SccLiftArchiveQueryRun (steinerUnarySccLiftArchiveQueryStart query archive)
      (sccLiftArchiveQueryCfg (some (.scan SccLiftArchiveQueryScan.main)) stream query [] archive)
      (steinerUnarySccLiftArchiveClock.eval archive.length) := by
  intro archive stream
  let first := initList SccLiftArchiveQueryCopy archive
  let last := steinerUnarySccLiftArchiveHalted rows
  let extra := sccLiftArchiveQueryTapes [] query [] []
  let returnTo := SccLiftArchiveQueryLabel.scan SccLiftArchiveQueryScan.main
  let mount := StackIndexEmbedding.mountedReturn sccLiftArchiveQueryCopySlots sccLiftArchiveQueryCopyTag returnTo extra
  have native := StackIndexEmbedding.mountedReturn_run sccLiftArchiveQueryCopySlots sccLiftArchiveQueryCopyTag
    returnTo extra (base := SccLiftArchiveQueryCopy.m) (host := sccLiftArchiveQueryProgram)
    (fun _ => rfl) (steinerUnarySccLiftArchiveMachine_run rows)
  have entered : mount first = steinerUnarySccLiftArchiveQueryStart query archive := by
    apply congrArg (fun tapes : SccLiftArchiveQueryTapes =>
      (⟨some (.copy SccLiftArchiveQueryCopy.main),sccLiftArchiveQueryInitial,tapes⟩ : SccLiftArchiveQueryHost.Cfg))
    apply sccLiftArchiveQueryCopyTapes [] query archive first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccLiftArchiveQueryCfg (some returnTo) stream query [] archive := by
    apply congrArg (fun tapes : SccLiftArchiveQueryTapes =>
      (⟨some returnTo,sccLiftArchiveQueryInitial,tapes⟩ : SccLiftArchiveQueryHost.Cfg))
    apply sccLiftArchiveQueryCopyTapes stream query archive last.stk
    intro i
    fin_cases i <;> rfl
  change SccLiftArchiveQueryRun (mount first) (mount last) (steinerUnarySccLiftArchiveClock.eval archive.length) at native
  rw [entered,returned] at native
  exact native

private theorem sccLiftArchiveQueryScanTapes (stream query best archive : SccLiftArchiveQueryWord)
    (live : Fin 17 → SccLiftArchiveQueryWord)
    (shape : ∀ i, live i = sccLiftArchiveQueryTapes stream query best archive (sccLiftArchiveQueryScanSlots i)) :
    StackIndexEmbedding.tapesAt sccLiftArchiveQueryScanSlots (fun i => (live i).map id)
      (sccLiftArchiveQueryTapes [] [] [] archive) = sccLiftArchiveQueryTapes stream query best archive := by
  funext port
  by_cases inside : port.val < 17
  · let i : Fin 17 := ⟨port.val,inside⟩
    have mounted : sccLiftArchiveQueryScanSlots i = port := Fin.ext rfl
    rw [← mounted,StackIndexEmbedding.tapesAt_image,List.map_id,shape]
  · have outside (i : Fin 17) : sccLiftArchiveQueryScanSlots i ≠ port := by
      intro same
      apply inside
      rw [← same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    have last : port=17 := by
      apply Fin.ext
      have upper := port.isLt
      change port.val=17
      omega
    subst port
    rfl

private noncomputable def sccLiftArchiveQueryScanRun {n : ℕ} (rows : List (SccLiftArchiveQueryRecord n))
    (key : SccLiftArchiveQueryArc n) (archive : SccLiftArchiveQueryWord) :
    let query := sccLiftArchiveQueryWord key
    let stream := encodeSteinerUnarySccCrossingStream rows []
    let reply := encodeSteinerUnarySccLiftBest (steinerUnarySccLiftRepresentative key rows)
    let width := (encodeSteinerUnarySccProjectionRecords rows).length+query.length
    SccLiftArchiveQueryRun (sccLiftArchiveQueryCfg (some (.scan SccLiftArchiveQueryScan.main)) stream query [] archive)
      (sccLiftArchiveQueryCfg (some .finish) [] query reply archive) (steinerUnarySccLiftScanClock.eval width) := by
  intro query stream reply width
  let first := steinerUnarySccLiftScanStart stream query []
  let last := steinerUnarySccLiftScanHalted [] query reply
  let extra := sccLiftArchiveQueryTapes [] [] [] archive
  let mount := StackIndexEmbedding.mountedReturn sccLiftArchiveQueryScanSlots sccLiftArchiveQueryScanTag .finish extra
  have native := StackIndexEmbedding.mountedReturn_run sccLiftArchiveQueryScanSlots sccLiftArchiveQueryScanTag
    .finish extra (base := SccLiftArchiveQueryScan.m) (host := sccLiftArchiveQueryProgram)
    (fun _ => rfl) (steinerUnarySccLiftScanMachine_run rows key [])
  have entered : mount first = sccLiftArchiveQueryCfg (some (.scan SccLiftArchiveQueryScan.main)) stream query [] archive := by
    apply congrArg (fun tapes : SccLiftArchiveQueryTapes =>
      (⟨some (.scan SccLiftArchiveQueryScan.main),sccLiftArchiveQueryInitial,tapes⟩ : SccLiftArchiveQueryHost.Cfg))
    apply sccLiftArchiveQueryScanTapes stream query [] archive first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccLiftArchiveQueryCfg (some .finish) [] query reply archive := by
    apply congrArg (fun tapes : SccLiftArchiveQueryTapes =>
      (⟨some .finish,sccLiftArchiveQueryInitial,tapes⟩ : SccLiftArchiveQueryHost.Cfg))
    apply sccLiftArchiveQueryScanTapes [] query reply archive last.stk
    intro i
    fin_cases i <;> rfl
  change SccLiftArchiveQueryRun (mount first) (mount last) (steinerUnarySccLiftScanClock.eval width) at native
  rw [entered,returned] at native
  exact native

/-- The initial archive copy and the bounded scan have a quadratic transition bound. -/
noncomputable def steinerUnarySccLiftArchiveQueryClock : Polynomial ℕ :=
  Polynomial.C 26*Polynomial.X^2+Polynomial.C 50*Polynomial.X+Polynomial.C 5

/-- Find an exact representative from the reversed records without discarding the archive. -/
noncomputable def steinerUnarySccLiftArchiveQueryMachine_run {n : ℕ} (rows : List (SccLiftArchiveQueryRecord n))
    (key : SccLiftArchiveQueryArc n) :
    let archive := encodeSteinerUnarySccLiftArchive rows
    let query := sccLiftArchiveQueryWord key
    let reply := encodeSteinerUnarySccLiftBest (steinerUnarySccLiftRepresentative key rows)
    let width := archive.length+query.length
    SccLiftArchiveQueryRun (steinerUnarySccLiftArchiveQueryStart query archive)
      (steinerUnarySccLiftArchiveQueryHalted query reply archive) (steinerUnarySccLiftArchiveQueryClock.eval width) := by
  intro archive query reply width
  have copy := sccLiftArchiveQueryCopyRun rows query
  have scan := sccLiftArchiveQueryScanRun rows key archive
  have finish : SccLiftArchiveQueryRun (sccLiftArchiveQueryCfg (some .finish) [] query reply archive)
      (steinerUnarySccLiftArchiveQueryHalted query reply archive) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := sccLiftArchiveQueryThen (sccLiftArchiveQueryThen copy scan) finish
  have same : (encodeSteinerUnarySccProjectionRecords rows).length+(sccLiftArchiveQueryWord key).length = width := by
    simp only [width,archive,query,encodeSteinerUnarySccLiftArchive,List.length_reverse]
  rw [same] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change steinerUnarySccLiftArchiveClock.eval archive.length+steinerUnarySccLiftScanClock.eval width+1 ≤ _
  simp only [steinerUnarySccLiftArchiveClock,steinerUnarySccLiftScanClock,steinerUnarySccLiftArchiveQueryClock,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  have bound : archive.length ≤ width := Nat.le_add_right _ _
  omega

/-- On a quotient crossing, the native query returns the exact least original arc used by the source lift. -/
noncomputable def steinerUnarySccLiftArchiveQueryMachine_run_crossing {n : ℕ} (graph : List (SccLiftArchiveQueryArc n))
    (key : SccLiftArchiveQueryArc n) (crossing : key.1 ≠ key.2) :
    let archive := encodeSteinerUnarySccLiftArchive (steinerUnarySccCondensationCrossings graph)
    let query := sccLiftArchiveQueryWord key
    let reply := encodeSteinerUnarySccLiftBest ((least? (crossingCandidates graph.toFinset key)).map ofLex)
    SccLiftArchiveQueryRun (steinerUnarySccLiftArchiveQueryStart query archive)
      (steinerUnarySccLiftArchiveQueryHalted query reply archive)
      (steinerUnarySccLiftArchiveQueryClock.eval (archive.length+query.length)) := by
  intro archive query reply
  have machine := steinerUnarySccLiftArchiveQueryMachine_run (steinerUnarySccCondensationCrossings graph) key
  have chosen : steinerUnarySccLiftRepresentative key (steinerUnarySccCondensationCrossings graph) =
      (least? (crossingCandidates graph.toFinset key)).map ofLex := by
    unfold steinerUnarySccLiftRepresentative
    rw [steinerUnarySccLiftCandidates_graph graph key crossing]
  rw [chosen] at machine
  exact machine

end OnlineReachabilityPreservers
