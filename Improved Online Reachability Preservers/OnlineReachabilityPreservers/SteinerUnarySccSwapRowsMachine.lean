import OnlineReachabilityPreservers.SteinerUnaryReverseGraphMachine
import OnlineReachabilityPreservers.SteinerUnaryCutRowsMachine
import OnlineReachabilityPreservers.SteinerStackTagging

/-! Swap the endpoints in the transposed connector rows, preserving their order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccSwapRowsChild := steinerUnaryReverseGraphMachine
private abbrev SccSwapRowsRaw := SteinerUnaryCappedRowsSymbol
private abbrev SccSwapRowsSymbol := SteinerGraphSeedStartSymbol
private abbrev SccSwapRowsWord := List SccSwapRowsSymbol
private def sccSwapRowsEnd : SccSwapRowsSymbol := steinerGraphSeedWordSymbol none
private def sccSwapRowsWire (symbol : SccSwapRowsRaw) : SccSwapRowsSymbol := Sum.inr (Sum.inr symbol)
private def sccSwapRowsRead : SccSwapRowsSymbol → Option SccSwapRowsRaw
  | .inr (.inr symbol) => some symbol
  | _ => none

private instance : Fintype SccSwapRowsSymbol := steinerUnaryCutRowsMachine.Γk₀Fin
private instance : Fintype SccSwapRowsChild.Λ := SccSwapRowsChild.ΛFin
private instance : Fintype SccSwapRowsChild.σ := SccSwapRowsChild.σFin

private inductive SccSwapRowsLabel where
  | mark | reverse (state : SccSwapRowsChild.Λ) | unmark
  deriving Fintype
private abbrev SccSwapRowsRegister := SccSwapRowsChild.σ
private abbrev SccSwapRowsCode := StackMachineTag.Program (Fin 3) SccSwapRowsSymbol SccSwapRowsLabel SccSwapRowsRegister
private def sccSwapRowsTag : StackMachineTag SccSwapRowsRaw SccSwapRowsSymbol
    SccSwapRowsChild.Λ SccSwapRowsLabel SccSwapRowsChild.σ SccSwapRowsRegister where
  writeSymbol := sccSwapRowsWire
  readSymbol := sccSwapRowsRead
  writeRegister := id
  readRegister := id
  writeLabel := .reverse
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccSwapRowsProgram : SccSwapRowsLabel → SccSwapRowsCode
  | .mark => push 0 (fun _ => sccSwapRowsEnd) (goto fun _ => .reverse SccSwapRowsChild.main)
  | .reverse state => sccSwapRowsTag.returningStatement .unmark (SccSwapRowsChild.m state)
  | .unmark => pop 0 (fun _ _ => SccSwapRowsChild.initialState) halt

/-- Reverse each directed row using the existing native endpoint swap. -/
abbrev steinerUnarySccSwapRowsMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := SccSwapRowsSymbol
  Λ := SccSwapRowsLabel
  σ := SccSwapRowsRegister
  main := .mark
  initialState := SccSwapRowsChild.initialState
  m := sccSwapRowsProgram

private abbrev SccSwapRowsHost := steinerUnarySccSwapRowsMachine
private def sccSwapRowsTapes (word : SccSwapRowsWord) : Fin 3 → SccSwapRowsWord :=
  fun i => if i=0 then word else []
private def sccSwapRowsCfg (label : Option SccSwapRowsLabel) (word : SccSwapRowsWord) : SccSwapRowsHost.Cfg :=
  ⟨label,SccSwapRowsChild.initialState,sccSwapRowsTapes word⟩
private abbrev SccSwapRowsRun (first last : SccSwapRowsHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccSwapRowsHost.step first (some last) ticks

private theorem sccSwapRowsFrame {n : ℕ} (rows : List (Fin n × Fin n)) :
    (encodeSteinerUnaryReverseGraph (0,rows.map steinerUnaryArcValues)).map sccSwapRowsWire =
      sccSwapRowsEnd::encodeSteinerUnaryCutRowStream rows := by
  simp only [encodeSteinerUnaryReverseGraph,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
    encodeSteinerUnaryCutRowStream,List.map_map,List.replicate_zero,List.nil_append,List.map_cons,sccSwapRowsEnd]
  rfl

private theorem sccSwapRowsReply {n : ℕ} (rows : List (Fin n × Fin n)) :
    (steinerUnaryReverseGraphAnswer (0,rows.map steinerUnaryArcValues)).map sccSwapRowsWire =
      sccSwapRowsEnd::encodeSteinerUnaryCutRowStream (rows.map Prod.swap) := by
  simpa only [steinerUnaryReverseGraphAnswer,List.map_map,Function.comp_def,steinerUnaryArcValues,Prod.swap_prod_mk,Prod.fst_swap,Prod.snd_swap]
    using sccSwapRowsFrame (rows.map Prod.swap)

private theorem sccSwapRowsReplace (word next : SccSwapRowsWord) :
    Function.update (sccSwapRowsTapes word) 0 next = sccSwapRowsTapes next := by
  funext i
  fin_cases i <;> rfl
private def sccSwapRowsOne {first last : SccSwapRowsHost.Cfg} (step : SccSwapRowsHost.step first=some last) :
    SccSwapRowsRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def sccSwapRowsThen {first middle last : SccSwapRowsHost.Cfg} {x y : ℕ}
    (before : SccSwapRowsRun first middle x) (after : SccSwapRowsRun middle last y) :
    SccSwapRowsRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def sccSwapRowsMark (word : SccSwapRowsWord) :
    SccSwapRowsRun (initList SccSwapRowsHost word) (sccSwapRowsCfg (some (.reverse SccSwapRowsChild.main)) (sccSwapRowsEnd::word)) 1 := by
  have start : initList SccSwapRowsHost word=sccSwapRowsCfg (some .mark) word := by
    apply congrArg (fun tapes : Fin 3 → SccSwapRowsWord => (⟨some .mark,SccSwapRowsChild.initialState,tapes⟩ : SccSwapRowsHost.Cfg))
    funext i
    fin_cases i <;> rfl
  rw [start]
  apply sccSwapRowsOne
  change some (⟨some (.reverse SccSwapRowsChild.main),SccSwapRowsChild.initialState,
    Function.update (sccSwapRowsTapes word) 0 (sccSwapRowsEnd::word)⟩ : SccSwapRowsHost.Cfg) = _
  rw [sccSwapRowsReplace]
  rfl

private def sccSwapRowsUnmark (word : SccSwapRowsWord) :
    SccSwapRowsRun (sccSwapRowsCfg (some .unmark) (sccSwapRowsEnd::word)) (haltList SccSwapRowsHost word) 1 := by
  have stop : haltList SccSwapRowsHost word=sccSwapRowsCfg none word := by
    apply congrArg (fun tapes : Fin 3 → SccSwapRowsWord => (⟨none,SccSwapRowsChild.initialState,tapes⟩ : SccSwapRowsHost.Cfg))
    funext i
    fin_cases i <;> rfl
  rw [stop]
  apply sccSwapRowsOne
  change some (⟨none,SccSwapRowsChild.initialState,Function.update (sccSwapRowsTapes (sccSwapRowsEnd::word)) 0 word⟩ :
    SccSwapRowsHost.Cfg) = _
  rw [sccSwapRowsReplace]
  rfl

private def sccSwapRowsRunChild {n : ℕ} (rows : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryCutRowStream rows
    let output := encodeSteinerUnaryCutRowStream (rows.map Prod.swap)
    SccSwapRowsRun (sccSwapRowsCfg (some (.reverse SccSwapRowsChild.main)) (sccSwapRowsEnd::input))
      (sccSwapRowsCfg (some .unmark) (sccSwapRowsEnd::output)) (3*(input.length+1)+2) := by
  intro input output
  let request : SteinerUnaryGraphQueryFrame := (0,rows.map steinerUnaryArcValues)
  let first := initList SccSwapRowsChild (encodeSteinerUnaryReverseGraph request)
  let last := haltList SccSwapRowsChild (steinerUnaryReverseGraphAnswer request)
  let mount := sccSwapRowsTag.returningConfiguration (K := Fin 3) .unmark
  have native := sccSwapRowsTag.evaluationReturning (K := Fin 3) .unmark (base := SccSwapRowsChild.m) (host := sccSwapRowsProgram)
    (fun _ => rfl) (steinerUnaryReverseGraphMachine_run request)
  have entered : mount first=sccSwapRowsCfg (some (.reverse SccSwapRowsChild.main)) (sccSwapRowsEnd::input) := by
    apply congrArg (fun tapes : Fin 3 → SccSwapRowsWord =>
      (⟨some (.reverse SccSwapRowsChild.main),SccSwapRowsChild.initialState,tapes⟩ : SccSwapRowsHost.Cfg))
    funext i
    fin_cases i
    · exact sccSwapRowsFrame rows
    · rfl
    · rfl
  have returned : mount last=sccSwapRowsCfg (some .unmark) (sccSwapRowsEnd::output) := by
    apply congrArg (fun tapes : Fin 3 → SccSwapRowsWord => (⟨some .unmark,SccSwapRowsChild.initialState,tapes⟩ : SccSwapRowsHost.Cfg))
    funext i
    fin_cases i
    · exact sccSwapRowsReply rows
    · rfl
    · rfl
  have len : (encodeSteinerUnaryReverseGraph request).length=input.length+1 := by
    have both := congrArg List.length (sccSwapRowsFrame rows)
    simpa only [request,input,List.length_map,List.length_cons] using both
  change SccSwapRowsRun (mount first) (mount last) (3*(encodeSteinerUnaryReverseGraph request).length+2) at native
  rw [entered,returned,len] at native
  exact native

/-- Swap endpoints with linear time in the original bare row stream. -/
noncomputable def steinerUnarySccSwapRowsClock : Polynomial ℕ := Polynomial.C 3*Polynomial.X+Polynomial.C 7

/-- Output every selected row in its original direction, preserving the input row order. -/
noncomputable def steinerUnarySccSwapRowsMachine_run {n : ℕ} (rows : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryCutRowStream rows
    let output := encodeSteinerUnaryCutRowStream (rows.map Prod.swap)
    TM2OutputsInTime steinerUnarySccSwapRowsMachine input (some output) (steinerUnarySccSwapRowsClock.eval input.length) := by
  intro input output
  have run := sccSwapRowsThen (sccSwapRowsThen (sccSwapRowsMark input) (sccSwapRowsRunChild rows)) (sccSwapRowsUnmark output)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(3*(input.length+1)+2)+1 ≤ _
  simp only [steinerUnarySccSwapRowsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
