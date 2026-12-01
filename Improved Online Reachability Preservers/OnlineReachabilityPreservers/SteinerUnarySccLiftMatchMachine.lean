import OnlineReachabilityPreservers.SteinerUnarySccArcArchiveComparisonMachine
import OnlineReachabilityPreservers.SteinerUnarySccLiftRecordMachine

/-! Match one archived original arc by its directed quotient arc. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccLiftMatchArc (n : ℕ) := Fin n × Fin n
private abbrev SccLiftMatchRecord (n : ℕ) := SccLiftMatchArc n × SccLiftMatchArc n
private abbrev SccLiftMatchSymbol := SteinerGraphSeedStartSymbol
private abbrev SccLiftMatchWord := List SccLiftMatchSymbol
private abbrev SccLiftMatchReader := steinerUnarySccLiftRecordMachine
private abbrev SccLiftMatchCompare := steinerUnarySccArcArchiveComparisonMachine

private instance : Fintype SccLiftMatchSymbol := SccLiftMatchReader.Γk₀Fin
private instance : Fintype SccLiftMatchReader.Λ := SccLiftMatchReader.ΛFin
private instance : Fintype SccLiftMatchReader.σ := SccLiftMatchReader.σFin
private instance : Fintype SccLiftMatchCompare.Λ := SccLiftMatchCompare.ΛFin
private instance : Fintype SccLiftMatchCompare.σ := SccLiftMatchCompare.σFin

private inductive SccLiftMatchLabel where
  | read (state : SccLiftMatchReader.Λ)
  | compare (state : SccLiftMatchCompare.Λ)
  | finish
  deriving Fintype

private abbrev SccLiftMatchRegister := SccLiftMatchReader.σ × SccLiftMatchCompare.σ
private abbrev SccLiftMatchCode :=
  StackMachineTag.Program (Fin 16) SccLiftMatchSymbol SccLiftMatchLabel SccLiftMatchRegister
private def sccLiftMatchInitial : SccLiftMatchRegister := (SccLiftMatchReader.initialState,SccLiftMatchCompare.initialState)

private def sccLiftMatchReadSlots : Fin 3 ↪ Fin 16 where
  toFun := ![0,2,3]
  inj' := by
    intro a b same
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def sccLiftMatchComparePort (rank : ℕ) : ℕ :=
  if rank=0 then 3 else if rank=1 then 1 else rank+2

private def sccLiftMatchCompareSlots : Fin 14 ↪ Fin 16 where
  toFun i := ⟨sccLiftMatchComparePort i.val,by
    have upper := i.isLt
    unfold sccLiftMatchComparePort
    split_ifs <;> omega⟩
  inj' := by
    intro a b same
    have ranks := congrArg (Fin.val : Fin 16 → ℕ) same
    change sccLiftMatchComparePort a.val = sccLiftMatchComparePort b.val at ranks
    apply Fin.ext
    unfold sccLiftMatchComparePort at ranks
    split_ifs at ranks <;> omega

private def sccLiftMatchReadTag : StackMachineTag SccLiftMatchSymbol SccLiftMatchSymbol
    SccLiftMatchReader.Λ SccLiftMatchLabel SccLiftMatchReader.σ SccLiftMatchRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,SccLiftMatchCompare.initialState)
  readRegister := Prod.fst
  writeLabel := .read
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftMatchCompareTag : StackMachineTag SccLiftMatchSymbol SccLiftMatchSymbol
    SccLiftMatchCompare.Λ SccLiftMatchLabel SccLiftMatchCompare.σ SccLiftMatchRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (SccLiftMatchReader.initialState,r)
  readRegister := Prod.snd
  writeLabel := .compare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftMatchProgram : SccLiftMatchLabel → SccLiftMatchCode
  | .read state => StackIndexEmbedding.statement sccLiftMatchReadSlots <|
      sccLiftMatchReadTag.returningStatement (.compare SccLiftMatchCompare.main) (SccLiftMatchReader.m state)
  | .compare state => StackIndexEmbedding.statement sccLiftMatchCompareSlots <|
      sccLiftMatchCompareTag.returningStatement .finish (SccLiftMatchCompare.m state)
  | .finish => halt

/-- Read the next crossing record and compare its directed quotient arc against a stored query. -/
abbrev steinerUnarySccLiftMatchMachine : FinTM2 where
  K := Fin 16
  k₀ := 0
  k₁ := 11
  Γ _ := SccLiftMatchSymbol
  Λ := SccLiftMatchLabel
  σ := SccLiftMatchRegister
  main := .read SccLiftMatchReader.main
  initialState := sccLiftMatchInitial
  m := sccLiftMatchProgram

private abbrev SccLiftMatchHost := steinerUnarySccLiftMatchMachine
private abbrev SccLiftMatchTapes := Fin 16 → SccLiftMatchWord

private def sccLiftMatchTapes (stream query original projected reply : SccLiftMatchWord) : SccLiftMatchTapes :=
  fun port => if port=0 then stream else if port=1 then query else if port=2 then original else if port=3 then projected
    else if port=11 then reply else []
private def sccLiftMatchCfg (label : Option SccLiftMatchLabel) (stream query original projected reply : SccLiftMatchWord) :
    SccLiftMatchHost.Cfg :=
  ⟨label,sccLiftMatchInitial,sccLiftMatchTapes stream query original projected reply⟩
private abbrev SccLiftMatchRun (first last : SccLiftMatchHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccLiftMatchHost.step first (some last) ticks

private def sccLiftMatchArchive {n : ℕ} (arc : SccLiftMatchArc n) : SccLiftMatchWord :=
  (encodeSteinerUnaryCutRowStream [arc]).reverse

/-- Start with the chronological stream on zero and the reversed query row on one. -/
def steinerUnarySccLiftMatchStart (stream query : SccLiftMatchWord) : steinerUnarySccLiftMatchMachine.Cfg :=
  sccLiftMatchCfg (some (.read SccLiftMatchReader.main)) stream query [] [] []

/-- The continuation and three archives are retained, and the reply is on tape eleven. -/
def steinerUnarySccLiftMatchHalted (stream query original projected reply : SccLiftMatchWord) :
    steinerUnarySccLiftMatchMachine.Cfg :=
  sccLiftMatchCfg none stream query original projected reply

private def sccLiftMatchThen {first middle last : SccLiftMatchHost.Cfg} {x y : ℕ}
    (before : SccLiftMatchRun first middle x) (after : SccLiftMatchRun middle last y) : SccLiftMatchRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccLiftMatchReadTapes (stream query original projected : SccLiftMatchWord)
    (live : Fin 3 → SccLiftMatchWord)
    (shape : ∀ i, live i = sccLiftMatchTapes stream query original projected [] (sccLiftMatchReadSlots i)) :
    StackIndexEmbedding.tapesAt sccLiftMatchReadSlots (fun i => (live i).map id)
      (sccLiftMatchTapes [] query [] [] []) = sccLiftMatchTapes stream query original projected [] := by
  funext port
  by_cases mounted : ∃ i, sccLiftMatchReadSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
  · have outside (i : Fin 3) : sccLiftMatchReadSlots i ≠ port := fun eq => mounted ⟨i,eq⟩
    have streamFree : port ≠ 0 := (outside 0).symm
    have originalFree : port ≠ 2 := (outside 1).symm
    have projectedFree : port ≠ 3 := (outside 2).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccLiftMatchTapes,streamFree,originalFree,projectedFree,ite_false]

private noncomputable def sccLiftMatchReadRun {n : ℕ} (row : SccLiftMatchRecord n) (key : SccLiftMatchArc n)
    (suffix : SccLiftMatchWord) :
    let input := encodeSteinerUnarySccLiftRecord row suffix
    let size := (encodeSteinerUnarySccLiftRecord row []).length
    let query := sccLiftMatchArchive key
    SccLiftMatchRun (steinerUnarySccLiftMatchStart input query)
      (sccLiftMatchCfg (some (.compare SccLiftMatchCompare.main)) suffix query
        (sccLiftMatchArchive row.1) (sccLiftMatchArchive row.2) [])
      (steinerUnarySccLiftRecordClock.eval size) := by
  intro input size query
  let first := initList SccLiftMatchReader input
  let last := steinerUnarySccLiftRecordHalted row suffix
  let extra := sccLiftMatchTapes [] query [] [] []
  let returnTo := SccLiftMatchLabel.compare SccLiftMatchCompare.main
  let mount := StackIndexEmbedding.mountedReturn sccLiftMatchReadSlots sccLiftMatchReadTag returnTo extra
  have native := StackIndexEmbedding.mountedReturn_run sccLiftMatchReadSlots sccLiftMatchReadTag returnTo
    extra (base := SccLiftMatchReader.m) (host := sccLiftMatchProgram) (fun _ => rfl)
    (steinerUnarySccLiftRecordMachine_run row suffix)
  have entered : mount first = steinerUnarySccLiftMatchStart input query := by
    apply congrArg (fun tapes : SccLiftMatchTapes =>
      (⟨some (.read SccLiftMatchReader.main),sccLiftMatchInitial,tapes⟩ : SccLiftMatchHost.Cfg))
    apply sccLiftMatchReadTapes input query [] [] first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccLiftMatchCfg (some returnTo) suffix query
      (sccLiftMatchArchive row.1) (sccLiftMatchArchive row.2) [] := by
    apply congrArg (fun tapes : SccLiftMatchTapes => (⟨some returnTo,sccLiftMatchInitial,tapes⟩ : SccLiftMatchHost.Cfg))
    apply sccLiftMatchReadTapes suffix query _ _ last.stk
    intro i
    fin_cases i <;> rfl
  change SccLiftMatchRun (mount first) (mount last) (steinerUnarySccLiftRecordClock.eval size) at native
  rw [entered,returned] at native
  exact native

private theorem sccLiftMatchCompareTapes (stream query original projected reply : SccLiftMatchWord)
    (live : Fin 14 → SccLiftMatchWord)
    (shape : ∀ i, live i = sccLiftMatchTapes stream query original projected reply (sccLiftMatchCompareSlots i)) :
    StackIndexEmbedding.tapesAt sccLiftMatchCompareSlots (fun i => (live i).map id)
      (sccLiftMatchTapes stream [] original [] []) = sccLiftMatchTapes stream query original projected reply := by
  funext port
  by_cases mounted : ∃ i, sccLiftMatchCompareSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
  · have outside (i : Fin 14) : sccLiftMatchCompareSlots i ≠ port := fun eq => mounted ⟨i,eq⟩
    have queryFree : port ≠ 1 := (outside 1).symm
    have projectedFree : port ≠ 3 := (outside 0).symm
    have replyFree : port ≠ 11 := (outside 9).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccLiftMatchTapes,queryFree,projectedFree,replyFree,ite_false]

private noncomputable def sccLiftMatchCompareRun {n : ℕ} (row : SccLiftMatchRecord n) (key : SccLiftMatchArc n)
    (suffix : SccLiftMatchWord) :
    let query := sccLiftMatchArchive key
    let original := sccLiftMatchArchive row.1
    let projected := sccLiftMatchArchive row.2
    let reply := steinerUnarySccArcComparisonReply row.2 key
    SccLiftMatchRun (sccLiftMatchCfg (some (.compare SccLiftMatchCompare.main)) suffix query original projected [])
      (sccLiftMatchCfg (some .finish) suffix query original projected reply)
      (steinerUnarySccArcArchiveComparisonClock.eval (projected.length+query.length)) := by
  intro query original projected reply
  let first := steinerUnarySccArcArchiveComparisonStart projected query
  let last := steinerUnarySccArcArchiveComparisonHalted projected query reply
  let extra := sccLiftMatchTapes suffix [] original [] []
  let mount := StackIndexEmbedding.mountedReturn sccLiftMatchCompareSlots sccLiftMatchCompareTag .finish extra
  have native := StackIndexEmbedding.mountedReturn_run sccLiftMatchCompareSlots sccLiftMatchCompareTag
    .finish extra (base := SccLiftMatchCompare.m) (host := sccLiftMatchProgram) (fun _ => rfl)
    (steinerUnarySccArcArchiveComparisonMachine_run row.2 key)
  have entered : mount first =
      sccLiftMatchCfg (some (.compare SccLiftMatchCompare.main)) suffix query original projected [] := by
    apply congrArg (fun tapes : SccLiftMatchTapes =>
      (⟨some (.compare SccLiftMatchCompare.main),sccLiftMatchInitial,tapes⟩ : SccLiftMatchHost.Cfg))
    apply sccLiftMatchCompareTapes suffix query original projected [] first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccLiftMatchCfg (some .finish) suffix query original projected reply := by
    apply congrArg (fun tapes : SccLiftMatchTapes => (⟨some .finish,sccLiftMatchInitial,tapes⟩ : SccLiftMatchHost.Cfg))
    apply sccLiftMatchCompareTapes suffix query original projected reply last.stk
    intro i
    fin_cases i <;> rfl
  change SccLiftMatchRun (mount first) (mount last)
    (steinerUnarySccArcArchiveComparisonClock.eval (projected.length+query.length)) at native
  rw [entered,returned] at native
  exact native

private theorem sccLiftMatchRecordSize {n : ℕ} (row : SccLiftMatchRecord n) :
    (encodeSteinerUnarySccLiftRecord row []).length =
      (encodeSteinerUnaryCutRowStream [row.1]).length+(encodeSteinerUnaryCutRowStream [row.2]).length := by
  simp only [encodeSteinerUnarySccLiftRecord,encodeSteinerUnarySccProjectionRecords,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.length_append]

/-- The record read and archived comparison are linear in their framed record and query. -/
noncomputable def steinerUnarySccLiftMatchClock : Polynomial ℕ := Polynomial.C 12*Polynomial.X+Polynomial.C 20

/-- Compare the projected arc exactly and retain the original candidate and all unopened records. -/
noncomputable def steinerUnarySccLiftMatchMachine_run {n : ℕ} (row : SccLiftMatchRecord n) (key : SccLiftMatchArc n)
    (suffix : SccLiftMatchWord) :
    let query := sccLiftMatchArchive key
    let original := sccLiftMatchArchive row.1
    let projected := sccLiftMatchArchive row.2
    let reply := steinerUnarySccArcComparisonReply row.2 key
    let size := (encodeSteinerUnarySccLiftRecord row []).length+query.length
    SccLiftMatchRun (steinerUnarySccLiftMatchStart (encodeSteinerUnarySccLiftRecord row suffix) query)
      (steinerUnarySccLiftMatchHalted suffix query original projected reply)
      (steinerUnarySccLiftMatchClock.eval size) := by
  intro query original projected reply size
  have read := sccLiftMatchReadRun row key suffix
  have compare := sccLiftMatchCompareRun row key suffix
  have finish : SccLiftMatchRun (sccLiftMatchCfg (some .finish) suffix query original projected reply)
      (steinerUnarySccLiftMatchHalted suffix query original projected reply) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := sccLiftMatchThen (sccLiftMatchThen read compare) finish
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [size,query,sccLiftMatchArchive,sccLiftMatchRecordSize,List.length_reverse,
    steinerUnarySccLiftRecordClock,steinerUnarySccArcArchiveComparisonClock,steinerUnarySccLiftMatchClock,
    Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_add]
  omega

end OnlineReachabilityPreservers
