import OnlineReachabilityPreservers.SteinerUnarySccArcComparisonFrameMachine

/-! Compare two ordinary directed adjacency rows, retaining their unary fields. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccArcRowsSymbol := SteinerGraphSeedStartSymbol
private abbrev SccArcRowsWord := List SccArcRowsSymbol
private abbrev SccArcRowsFrame := steinerUnarySccArcComparisonFrameMachine
private abbrev SccArcRowsCompare := steinerUnarySccArcComparisonMachine

private instance : Fintype SccArcRowsSymbol := SccArcRowsFrame.Γk₀Fin
private instance : Fintype SccArcRowsFrame.Λ := SccArcRowsFrame.ΛFin
private instance : Fintype SccArcRowsFrame.σ := SccArcRowsFrame.σFin
private instance : Fintype SccArcRowsCompare.Λ := SccArcRowsCompare.ΛFin
private instance : Fintype SccArcRowsCompare.σ := SccArcRowsCompare.σFin

private inductive SccArcRowsLabel where
  | frame (state : SccArcRowsFrame.Λ)
  | compare (state : SccArcRowsCompare.Λ)
  | finish
  deriving Fintype

private abbrev SccArcRowsRegister := SccArcRowsFrame.σ × SccArcRowsCompare.σ
private abbrev SccArcRowsCode := StackMachineTag.Program (Fin 12) SccArcRowsSymbol SccArcRowsLabel SccArcRowsRegister
private def sccArcRowsInitial : SccArcRowsRegister := (SccArcRowsFrame.initialState,SccArcRowsCompare.initialState)

private def sccArcRowsFrameSlots : Fin 7 ↪ Fin 12 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) same)

private def sccArcRowsCompareSlots : Fin 6 ↪ Fin 12 where
  toFun := ![1,7,8,9,10,11]
  inj' := by
    intro a b equal
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def sccArcRowsFrameTag : StackMachineTag SccArcRowsSymbol SccArcRowsSymbol
    SccArcRowsFrame.Λ SccArcRowsLabel SccArcRowsFrame.σ SccArcRowsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,SccArcRowsCompare.initialState)
  readRegister := Prod.fst
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccArcRowsCompareTag : StackMachineTag SccArcRowsSymbol SccArcRowsSymbol
    SccArcRowsCompare.Λ SccArcRowsLabel SccArcRowsCompare.σ SccArcRowsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (SccArcRowsFrame.initialState,r)
  readRegister := Prod.snd
  writeLabel := .compare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccArcRowsProgram : SccArcRowsLabel → SccArcRowsCode
  | .frame state => StackIndexEmbedding.statement sccArcRowsFrameSlots <|
      sccArcRowsFrameTag.returningStatement (.compare SccArcRowsCompare.main) (SccArcRowsFrame.m state)
  | .compare state => StackIndexEmbedding.statement sccArcRowsCompareSlots <|
      sccArcRowsCompareTag.returningStatement .finish (SccArcRowsCompare.m state)
  | .finish => halt

/-- Frame and compare the two ordinary rows with the verified native workers. -/
abbrev steinerUnarySccArcRowsComparisonMachine : FinTM2 where
  K := Fin 12
  k₀ := 0
  k₁ := 7
  Γ _ := SccArcRowsSymbol
  Λ := SccArcRowsLabel
  σ := SccArcRowsRegister
  main := .frame SccArcRowsFrame.main
  initialState := sccArcRowsInitial
  m := sccArcRowsProgram

private abbrev SccArcRowsHost := steinerUnarySccArcRowsComparisonMachine
private abbrev SccArcRowsTapes := Fin 12 → SccArcRowsWord
private def sccArcRowsCfg (label : Option SccArcRowsLabel) (tapes : SccArcRowsTapes) : SccArcRowsHost.Cfg :=
  ⟨label,sccArcRowsInitial,tapes⟩
private abbrev SccArcRowsRun (first last : SccArcRowsHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccArcRowsHost.step first (some last) ticks

private def sccArcRowsExtend (tapes : Fin 7 → SccArcRowsWord) : SccArcRowsTapes :=
  fun port => if inside : port.val < 7 then tapes ⟨port.val,inside⟩ else []

private theorem sccArcRowsExtend_exact (tapes : Fin 7 → SccArcRowsWord) :
    StackIndexEmbedding.tapesAt sccArcRowsFrameSlots (fun i => (tapes i).map id) (fun _ => []) =
      sccArcRowsExtend tapes := by
  funext port
  by_cases inside : port.val < 7
  · let i : Fin 7 := ⟨port.val,inside⟩
    have mapped : sccArcRowsFrameSlots i = port := Fin.ext rfl
    rw [← mapped,StackIndexEmbedding.tapesAt_image,List.map_id]
    change tapes i = if bound : i.val < 7 then tapes ⟨i.val,bound⟩ else []
    rw [dite_eq_left i.isLt]
  · have outside (i : Fin 7) : sccArcRowsFrameSlots i ≠ port := by
      intro same
      apply inside
      rw [← same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,sccArcRowsExtend,dite_eq_right inside]

private def sccArcRowsArchive {n : ℕ} (left right : Fin n × Fin n) (suffix : SccArcRowsWord) : SccArcRowsTapes :=
  sccArcRowsExtend (steinerUnarySccArcComparisonFrameHalted left right suffix).stk

private def sccArcRowsPark {n : ℕ} (left right : Fin n × Fin n) (suffix : SccArcRowsWord) : SccArcRowsTapes :=
  Function.update (sccArcRowsArchive left right suffix) 1 []

/-- The comparison reply is on tape seven, with the suffix on zero and the four saved fields on two through five. -/
def steinerUnarySccArcRowsComparisonHalted {n : ℕ} (left right : Fin n × Fin n) (suffix : SccArcRowsWord) :
    steinerUnarySccArcRowsComparisonMachine.Cfg :=
  sccArcRowsCfg none (Function.update (sccArcRowsPark left right suffix) 7 (steinerUnarySccArcComparisonReply left right))

private def sccArcRowsThen {first middle last : SccArcRowsHost.Cfg} {x y : ℕ}
    (before : SccArcRowsRun first middle x) (after : SccArcRowsRun middle last y) : SccArcRowsRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def sccArcRowsRunFrame {n : ℕ} (left right : Fin n × Fin n) (suffix : SccArcRowsWord) :
    let input := encodeSteinerUnarySccArcComparisonFrame left right suffix
    let size := (encodeSteinerUnarySccArcComparisonFrame left right []).length
    SccArcRowsRun (initList SccArcRowsHost input)
      (sccArcRowsCfg (some (.compare SccArcRowsCompare.main)) (sccArcRowsArchive left right suffix))
      (steinerUnarySccArcComparisonFrameClock.eval size) := by
  intro input size
  let first := initList SccArcRowsFrame input
  let last := steinerUnarySccArcComparisonFrameHalted left right suffix
  let extra : SccArcRowsTapes := fun _ => []
  let mount := StackIndexEmbedding.mountedReturn sccArcRowsFrameSlots sccArcRowsFrameTag
    (.compare SccArcRowsCompare.main) extra
  have native := StackIndexEmbedding.mountedReturn_run sccArcRowsFrameSlots sccArcRowsFrameTag
    (.compare SccArcRowsCompare.main) extra (base := SccArcRowsFrame.m) (host := sccArcRowsProgram)
    (fun _ => rfl) (steinerUnarySccArcComparisonFrameMachine_run left right suffix)
  have entered : mount first = initList SccArcRowsHost input := by
    apply congrArg (sccArcRowsCfg (some (.frame SccArcRowsFrame.main)))
    change StackIndexEmbedding.tapesAt sccArcRowsFrameSlots (fun i => (first.stk i).map id) (fun _ => []) = _
    rw [sccArcRowsExtend_exact]
    funext port
    fin_cases port <;> rfl
  have returned : mount last = sccArcRowsCfg (some (.compare SccArcRowsCompare.main))
      (sccArcRowsArchive left right suffix) := by
    apply congrArg (sccArcRowsCfg (some (.compare SccArcRowsCompare.main)))
    exact sccArcRowsExtend_exact last.stk
  change SccArcRowsRun (mount first) (mount last) (steinerUnarySccArcComparisonFrameClock.eval size) at native
  rw [entered,returned] at native
  exact native

private noncomputable def sccArcRowsRunCompare {n : ℕ} (left right : Fin n × Fin n) (suffix : SccArcRowsWord) :
    let size := (encodeSteinerUnarySccArcComparison left right []).length
    let last := steinerUnarySccArcRowsComparisonHalted left right suffix
    SccArcRowsRun (sccArcRowsCfg (some (.compare SccArcRowsCompare.main)) (sccArcRowsArchive left right suffix))
      (sccArcRowsCfg (some .finish) last.stk) (steinerUnarySccArcComparisonClock.eval size) := by
  intro size result
  let input := encodeSteinerUnarySccArcComparison left right []
  let reply := steinerUnarySccArcComparisonReply left right
  let first := initList SccArcRowsCompare input
  let last := steinerUnarySccArcComparisonHalted [] reply
  let extra := sccArcRowsPark left right suffix
  let mount := StackIndexEmbedding.mountedReturn sccArcRowsCompareSlots sccArcRowsCompareTag .finish extra
  have native := StackIndexEmbedding.mountedReturn_run sccArcRowsCompareSlots sccArcRowsCompareTag .finish extra
    (base := SccArcRowsCompare.m) (host := sccArcRowsProgram) (fun _ => rfl)
    (steinerUnarySccArcComparisonMachine_run left right [])
  have vacant : ∀ k, extra (sccArcRowsCompareSlots k) = [] := by
    intro k
    fin_cases k <;> rfl
  have inputTapes : ∀ k, first.stk k = if k=0 then input else [] := by
    intro k
    fin_cases k <;> rfl
  have replyTapes : ∀ k, last.stk k = if k=1 then reply else [] := by
    intro k
    fin_cases k <;> rfl
  have entered : mount first = sccArcRowsCfg (some (.compare SccArcRowsCompare.main))
      (Function.update extra (sccArcRowsCompareSlots 0) input) :=
    StackIndexEmbedding.mountedReturn_singleton sccArcRowsCompareSlots sccArcRowsCompareTag
      .finish extra vacant rfl first 0 input (.compare SccArcRowsCompare.main) sccArcRowsInitial rfl rfl inputTapes
  have returned : mount last = sccArcRowsCfg (some .finish) result.stk :=
    StackIndexEmbedding.mountedReturn_singleton sccArcRowsCompareSlots sccArcRowsCompareTag
      .finish extra vacant rfl last 1 reply .finish sccArcRowsInitial rfl rfl replyTapes
  have inputAt : sccArcRowsArchive left right suffix 1 = input := rfl
  have initialized : Function.update extra (sccArcRowsCompareSlots 0) input =
      sccArcRowsArchive left right suffix := by
    change Function.update (Function.update (sccArcRowsArchive left right suffix) 1 []) 1 input = _
    rw [Function.update_idem,← inputAt,Function.update_eq_self]
  change SccArcRowsRun (mount first) (mount last) (steinerUnarySccArcComparisonClock.eval size) at native
  rw [entered,returned] at native
  rw [initialized] at native
  exact native

/-- Framing, directed comparison, and the final halt cost linear time in the two encoded rows. -/
noncomputable def steinerUnarySccArcRowsComparisonClock : Polynomial ℕ :=
  Polynomial.C 8*Polynomial.X+Polynomial.C 13

/-- Return exact directed comparison flags on the two ordinary rows and preserve their four fields. -/
noncomputable def steinerUnarySccArcRowsComparisonMachine_run {n : ℕ} (left right : Fin n × Fin n)
    (suffix : SccArcRowsWord) :
    let input := encodeSteinerUnarySccArcComparisonFrame left right suffix
    let size := (encodeSteinerUnarySccArcComparisonFrame left right []).length
    SccArcRowsRun (initList steinerUnarySccArcRowsComparisonMachine input)
      (steinerUnarySccArcRowsComparisonHalted left right suffix)
      (steinerUnarySccArcRowsComparisonClock.eval size) := by
  intro input size
  let result := steinerUnarySccArcRowsComparisonHalted left right suffix
  have frame := sccArcRowsRunFrame left right suffix
  have compare := sccArcRowsRunCompare left right suffix
  have finish : SccArcRowsRun (sccArcRowsCfg (some .finish) result.stk) result 1 :=
    ⟨⟨1,rfl⟩,le_rfl⟩
  have run := sccArcRowsThen (sccArcRowsThen frame compare) finish
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  rw [← steinerUnarySccArcComparisonFrame_length left right]
  simp only [size,steinerUnarySccArcRowsComparisonClock,steinerUnarySccArcComparisonFrameClock,
    steinerUnarySccArcComparisonClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
