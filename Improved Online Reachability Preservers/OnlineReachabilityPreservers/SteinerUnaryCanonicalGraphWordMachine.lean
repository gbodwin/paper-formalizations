import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryCanonicalArcMachine

/-! Deliver the full graph word after the original arc normalization. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CanonGraphArc := steinerUnaryCanonicalArcMachine
private abbrev CanonGraphSymbol := SteinerUnaryCappedRowsSymbol
private def canonGraphTally : CanonGraphSymbol := Sum.inr (some true)
private def canonGraphEnd : CanonGraphSymbol := Sum.inr none
private abbrev canonGraphCount (n : ℕ) := List.replicate n canonGraphTally
private instance : Fintype CanonGraphArc.Λ := CanonGraphArc.ΛFin
private instance : Fintype CanonGraphArc.σ := CanonGraphArc.σFin

/-- The normalized arc order retains the original complete vertex header. -/
theorem steinerUnaryCanonicalGraphWord_shape {n : ℕ} (rows : List (Fin n × Fin n)) :
    encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries rows.toFinset) =
      canonGraphCount n++canonGraphEnd::steinerUnaryCanonicalArcAnswer rows := by
  simp only [encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
    List.map_append,List.map_replicate,List.map_cons,steinerUnaryCanonicalArcAnswer,canonGraphEnd]
  rfl

private inductive CanonGraphLabel where
  | count | restore | arc (label : CanonGraphArc.Λ) | field | emit
  deriving Fintype
private abbrev CanonGraphRegister := Option CanonGraphSymbol × CanonGraphArc.σ
private abbrev CanonGraphCode := StackMachineTag.Program (Fin 12) CanonGraphSymbol CanonGraphLabel CanonGraphRegister
private def canonGraphRegister (seen : Option CanonGraphSymbol) : CanonGraphRegister := (seen,CanonGraphArc.initialState)
private def canonGraphInitial := canonGraphRegister none
private def canonGraphEntry : CanonGraphLabel := .arc CanonGraphArc.main
private def canonGraphSlots : Fin 10 ↪ Fin 12 := Fin.castLEEmb (by decide)
private def canonGraphTag : StackMachineTag CanonGraphSymbol CanonGraphSymbol CanonGraphArc.Λ CanonGraphLabel CanonGraphArc.σ CanonGraphRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .arc
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def canonGraphMove (source destination : Fin 12) (apart : source ≠ destination) (label : CanonGraphLabel)
    (next : Option CanonGraphLabel) : StackPrefixMove (Fin 12) CanonGraphSymbol CanonGraphLabel CanonGraphRegister where
  source := source
  destination := destination
  apart := apart
  again := label
  after := next
  delimiter := none
  insert := []
  initial := canonGraphInitial
  record := canonGraphRegister
  read := Prod.fst
  read_record _ := rfl

private def canonGraphRestore := canonGraphMove 11 5 (by decide) .restore (some canonGraphEntry)
private def canonGraphEmit := canonGraphMove 10 0 (by decide) .emit none
private def canonGraphNext (label : CanonGraphLabel) : CanonGraphCode := load (fun _ => canonGraphInitial) (goto fun _ => label)
private def canonGraphPut (slot : Fin 12) (word : CanonGraphSymbol) (rest : CanonGraphCode) : CanonGraphCode := push slot (fun _ => word) rest

private def canonGraphProgram : CanonGraphLabel → CanonGraphCode
  | .count => pop 5 (fun _ => canonGraphRegister) <|
      branch (fun r => decide (r.1 = some canonGraphTally))
        (canonGraphPut 10 canonGraphTally (canonGraphPut 11 canonGraphTally (canonGraphNext .count)))
        (canonGraphPut 5 canonGraphEnd (canonGraphNext .restore))
  | .restore => canonGraphRestore.code
  | .arc label => StackIndexEmbedding.statement canonGraphSlots (canonGraphTag.returningStatement .field (CanonGraphArc.m label))
  | .field => canonGraphPut 0 canonGraphEnd (canonGraphNext .emit)
  | .emit => canonGraphEmit.code

/-- Keep a copy of the original vertex count while canonicalizing the raw arc rows. -/
abbrev steinerUnaryCanonicalGraphWordMachine : FinTM2 where
  K := Fin 12
  k₀ := 5
  k₁ := 0
  Γ _ := CanonGraphSymbol
  Λ := CanonGraphLabel
  σ := CanonGraphRegister
  m := canonGraphProgram
  initialState := canonGraphInitial
  main := .count

private abbrev CanonGraphHost := steinerUnaryCanonicalGraphWordMachine
private def canonGraphTapes (word input saved work : List CanonGraphSymbol) : Fin 12 → List CanonGraphSymbol :=
  ![word,[],[],[],[],input,[],[],[],[],saved,work]
private def canonGraphCfg (label : Option CanonGraphLabel) (word input saved work : List CanonGraphSymbol) : CanonGraphHost.Cfg :=
  ⟨label,canonGraphInitial,canonGraphTapes word input saved work⟩
private abbrev CanonGraphRun (a b : CanonGraphHost.Cfg) (time : ℕ) := EvalsToInTime CanonGraphHost.step a (some b) time
private def canonGraphThen {a b c : CanonGraphHost.Cfg} {x y : ℕ} (first : CanonGraphRun a b x) (second : CanonGraphRun b c y) : CanonGraphRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second
private def canonGraphTick {a b : CanonGraphHost.Cfg} (step : CanonGraphHost.step a = some b) : CanonGraphRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def canonGraphSave (n : ℕ) (rows saved work : List CanonGraphSymbol) :
    CanonGraphRun (canonGraphCfg (some .count) [] (canonGraphCount n++canonGraphEnd::rows) saved work)
      (canonGraphCfg (some .restore) [] (canonGraphEnd::rows) (canonGraphCount n++saved) (canonGraphCount n++work)) (n+1) := by
  induction n generalizing saved work with
  | zero =>
    refine canonGraphTick ?_
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some CanonGraphLabel.restore) canonGraphInitial)
    funext slot
    fin_cases slot <;> rfl
  | succ n ih =>
    let more := canonGraphCount n++canonGraphEnd::rows
    have one : CanonGraphRun (canonGraphCfg (some .count) [] (canonGraphTally::more) saved work)
        (canonGraphCfg (some .count) [] more (canonGraphTally::saved) (canonGraphTally::work)) 1 := by
      refine canonGraphTick ?_
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some CanonGraphLabel.count) canonGraphInitial)
      funext slot
      fin_cases slot <;> rfl
    have moreRun := ih (canonGraphTally::saved) (canonGraphTally::work)
    have run := canonGraphThen one moreRun
    have grow (tail : List CanonGraphSymbol) : canonGraphCount n++canonGraphTally::tail = canonGraphCount (n+1)++tail := by
      change List.replicate n canonGraphTally++canonGraphTally::tail = List.replicate (n+1) canonGraphTally++tail
      rw [List.replicate_succ']
      simp only [List.append_assoc,List.singleton_append]
    have steps : 1+(n+1) = (n+1)+1 := by omega
    rw [grow saved,grow work,steps] at run
    exact run

private def canonGraphRestoreRun (n : ℕ) (rows : List CanonGraphSymbol) :
    CanonGraphRun (canonGraphCfg (some .restore) [] (canonGraphEnd::rows) (canonGraphCount n) (canonGraphCount n))
      (canonGraphCfg (some canonGraphEntry) [] (canonGraphCount n++canonGraphEnd::rows) (canonGraphCount n) []) (n+1) := by
  let word := canonGraphCount n
  let tapes := canonGraphTapes [] (canonGraphEnd::rows) word word
  have move := canonGraphRestore.runAll (host := canonGraphProgram) rfl word tapes rfl rfl
  have after : canonGraphRestore.afterTapes word [] tapes = canonGraphTapes [] (word++canonGraphEnd::rows) word [] := by
    change Function.update (Function.update tapes 5 ([]++word.reverse++canonGraphEnd::rows)) 11 [] = _
    simp only [word,List.nil_append,List.reverse_replicate]
    funext slot
    fin_cases slot <;> rfl
  rw [after,List.length_replicate] at move
  exact move

private theorem canonGraphInput {n : ℕ} (rows : List (Fin n × Fin n)) :
    encodeSteinerUnaryGraphHopCodes rows = canonGraphCount n++canonGraphEnd::(encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).map Sum.inr := by
  simp only [encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
    List.map_append,List.map_replicate,List.map_cons,canonGraphEnd]
  rfl

private noncomputable def canonGraphArcStage {n : ℕ} (rows : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    let output := steinerUnaryCanonicalArcAnswer rows
    CanonGraphRun (canonGraphCfg (some canonGraphEntry) [] input (canonGraphCount n) [])
      (canonGraphCfg (some .field) output [] (canonGraphCount n) []) (steinerUnaryCanonicalArcTime input.length) := by
  let input := encodeSteinerUnaryGraphHopCodes rows
  let output := steinerUnaryCanonicalArcAnswer rows
  let extra := canonGraphTapes [] [] (canonGraphCount n) []
  have vacant (slot : Fin 10) : extra (canonGraphSlots slot) = [] := by fin_cases slot <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton canonGraphSlots canonGraphTag .field extra vacant rfl
    (initList CanonGraphArc input) 5 input canonGraphEntry canonGraphInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton canonGraphSlots canonGraphTag .field extra vacant rfl
    (haltList CanonGraphArc output) 0 output .field canonGraphInitial rfl rfl (fun _ => rfl)
  have liveEq : Function.update extra (canonGraphSlots 5) input = (canonGraphCfg (some canonGraphEntry) [] input (canonGraphCount n) []).stk := by
    funext slot
    fin_cases slot <;> rfl
  have doneEq : Function.update extra (canonGraphSlots 0) output = (canonGraphCfg (some .field) output [] (canonGraphCount n) []).stk := by
    funext slot
    fin_cases slot <;> rfl
  have run := StackIndexEmbedding.mountedReturn_run canonGraphSlots canonGraphTag .field extra
    (base := CanonGraphArc.m) (host := canonGraphProgram) (fun _ => rfl) (steinerUnaryCanonicalArcMachine_run rows)
  change StackIndexEmbedding.mountedReturn canonGraphSlots canonGraphTag .field extra (initList CanonGraphArc input) = _ at start
  rw [start,finish,liveEq,doneEq] at run
  exact run

private def canonGraphFinish (n : ℕ) (output : List CanonGraphSymbol) :
    CanonGraphRun (canonGraphCfg (some .field) output [] (canonGraphCount n) [])
      (canonGraphCfg none (canonGraphCount n++canonGraphEnd::output) [] [] []) (n+2) := by
  let word := canonGraphCount n
  let tail := canonGraphEnd::output
  have delimiter : CanonGraphRun (canonGraphCfg (some .field) output [] word [])
      (canonGraphCfg (some .emit) tail [] word []) 1 := by
    refine canonGraphTick ?_
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some CanonGraphLabel.emit) canonGraphInitial)
    funext slot
    fin_cases slot <;> rfl
  let tapes := canonGraphTapes tail [] word []
  have move := canonGraphEmit.runAll (host := canonGraphProgram) rfl word tapes rfl rfl
  have after : canonGraphEmit.afterTapes word [] tapes = canonGraphTapes (word++tail) [] [] [] := by
    change Function.update (Function.update tapes 0 ([]++word.reverse++tail)) 10 [] = _
    simp only [word,List.nil_append,List.reverse_replicate]
    funext slot
    fin_cases slot <;> rfl
  rw [after,List.length_replicate] at move
  have finish : CanonGraphRun (canonGraphCfg (some .emit) tail [] word []) (canonGraphCfg none (word++tail) [] [] []) (n+1) := move
  have run := canonGraphThen delimiter finish
  simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using run

/-- Raw graph normalization has a uniform polynomial clock. -/
noncomputable def steinerUnaryCanonicalGraphWordClock : Polynomial ℕ :=
  steinerUnaryCanonicalArcPolynomial+Polynomial.C 3*Polynomial.X+Polynomial.C 4

/-- The normalized word is the exact original graph with the complete vertex header and canonical arc order. -/
noncomputable def steinerUnaryCanonicalGraphWordMachine_run {n : ℕ} (rows : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryGraphHopCodes rows
    let output := encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries rows.toFinset)
    TM2OutputsInTime steinerUnaryCanonicalGraphWordMachine raw (some output) (steinerUnaryCanonicalGraphWordClock.eval raw.length) := by
  let raw := encodeSteinerUnaryGraphHopCodes rows
  let chars := (encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).map (Sum.inr : Option Bool → CanonGraphSymbol)
  let output := encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries rows.toFinset)
  have save := canonGraphSave n chars [] []
  have restore := canonGraphRestoreRun n chars
  have archive : CanonGraphRun (canonGraphCfg (some .count) [] raw [] [])
      (canonGraphCfg (some canonGraphEntry) [] raw (canonGraphCount n) []) ((n+1)+(n+1)) := by
    have run := canonGraphThen (by simpa only [List.append_nil] using save) restore
    rw [← canonGraphInput rows] at run
    exact run
  have canonical := canonGraphArcStage rows
  have finish := canonGraphFinish n (steinerUnaryCanonicalArcAnswer rows)
  have run := canonGraphThen (canonGraphThen archive canonical) finish
  rw [← steinerUnaryCanonicalGraphWord_shape rows] at run
  have begin : canonGraphCfg (some .count) [] raw [] [] = initList CanonGraphHost raw := by
    apply congrArg (TM2.Cfg.mk (some CanonGraphLabel.count) canonGraphInitial)
    funext slot
    fin_cases slot <;> rfl
  have halt : canonGraphCfg none output [] [] [] = haltList CanonGraphHost output := by
    apply congrArg (TM2.Cfg.mk none canonGraphInitial)
    funext slot
    fin_cases slot <;> rfl
  rw [begin,halt] at run
  have count : n ≤ raw.length := by
    change n ≤ (encodeSteinerUnaryGraphHopCodes rows).length
    rw [canonGraphInput]
    simp only [List.length_append,List.length_cons,List.length_replicate]
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (n+1+(n+1))+steinerUnaryCanonicalArcTime raw.length+(n+2) ≤ steinerUnaryCanonicalGraphWordClock.eval raw.length
  simp only [steinerUnaryCanonicalGraphWordClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    steinerUnaryCanonicalArcPolynomial_eval]
  omega

/-- The full normalized graph retains a cubic bound in the input size. -/
theorem steinerUnaryCanonicalGraphWord_length_le {n : ℕ} (rows : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryGraphHopCodes rows).length
    (encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries rows.toFinset)).length ≤ X+2*X^3 := by
  intro X
  rw [steinerUnaryCanonicalGraphWord_shape]
  simp only [List.length_append,List.length_cons,List.length_replicate]
  have count : n+1 ≤ X := by
    change _ ≤ (encodeSteinerUnaryGraphHopCodes rows).length
    rw [canonGraphInput]
    simp only [List.length_append,List.length_cons,List.length_replicate]
    omega
  have arcRows := steinerUnaryCanonicalArcAnswer_length_le rows
  have cubed := Nat.pow_le_pow_left (show n ≤ X by omega) 3
  omega

end OnlineReachabilityPreservers
