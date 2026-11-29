import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestPathFrameMachine

/-! Select and frame the exact lookup rows directly from two decoded forest vertices. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- An exact candidate query frame, or the rejection marker for a nonstructural arc. -/
def steinerUnaryForestDecodedQueriesAnswer
    (pair : SteinerForestRankFields × SteinerForestRankFields) : List SteinerForestArcHeaderSymbol :=
  encodeSteinerUnaryForestArcQueryFrame (steinerForestFieldsArcQueryFrame pair.1 pair.2)

private abbrev DecodedHeader := steinerUnaryForestArcHeaderMachine
private abbrev DecodedShape := steinerUnaryForestArcShapeMachine
private abbrev DecodedFrame := steinerUnaryForestPathFrameMachine
private abbrev DecodedSymbol := SteinerForestArcHeaderSymbol

private instance : Fintype DecodedHeader.Λ := DecodedHeader.ΛFin
private instance : Fintype DecodedHeader.σ := DecodedHeader.σFin
private instance : Fintype DecodedShape.Λ := DecodedShape.ΛFin
private instance : Fintype DecodedShape.σ := DecodedShape.σFin
private instance : Fintype DecodedFrame.Λ := DecodedFrame.ΛFin
private instance : Fintype DecodedFrame.σ := DecodedFrame.σFin

private inductive DecodedQueryLabel
  | header (label : DecodedHeader.Λ)
  | shape (label : DecodedShape.Λ)
  | frame (label : DecodedFrame.Λ)
  | finish
  deriving Fintype

private abbrev DecodedQueryRegister := DecodedHeader.σ × DecodedShape.σ × DecodedFrame.σ
private abbrev DecodedQueryCode :=
  StackMachineTag.Program (Fin 10) DecodedSymbol DecodedQueryLabel DecodedQueryRegister
private abbrev DecodedQueryTapes := Fin 10 → List DecodedSymbol

private def decodedQueryInitial : DecodedQueryRegister :=
  (DecodedHeader.initialState,DecodedShape.initialState,DecodedFrame.initialState)

private def decodedHeaderSlots : Fin 7 ↪ Fin 10 where
  toFun i := i.castLE (by decide)
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) h)

private def decodedShapeSlots : Fin 10 ↪ Fin 10 where
  toFun := ![6,1,2,3,4,5,0,7,8,9]
  inj' := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all

private def decodedFrameSlots : Fin 9 ↪ Fin 10 where
  toFun := ![9,1,2,3,4,5,6,7,8]
  inj' := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all

private def decodedHeaderTag :
    StackMachineTag DecodedSymbol DecodedSymbol DecodedHeader.Λ DecodedQueryLabel DecodedHeader.σ DecodedQueryRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .header
  writeRegister register := (register,DecodedShape.initialState,DecodedFrame.initialState)
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def decodedShapeTag :
    StackMachineTag DecodedSymbol DecodedSymbol DecodedShape.Λ DecodedQueryLabel DecodedShape.σ DecodedQueryRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .shape
  writeRegister register := (DecodedHeader.initialState,register,DecodedFrame.initialState)
  readRegister register := register.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def decodedFrameTag :
    StackMachineTag DecodedSymbol DecodedSymbol DecodedFrame.Λ DecodedQueryLabel DecodedFrame.σ DecodedQueryRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .frame
  writeRegister register := (DecodedHeader.initialState,DecodedShape.initialState,register)
  readRegister register := register.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def decodedQueryProgram : DecodedQueryLabel → DecodedQueryCode
  | .header label => StackIndexEmbedding.statement decodedHeaderSlots
      (decodedHeaderTag.returningStatement (.shape DecodedShape.main) (DecodedHeader.m label))
  | .shape label => StackIndexEmbedding.statement decodedShapeSlots
      (decodedShapeTag.returningStatement (.frame DecodedFrame.main) (DecodedShape.m label))
  | .frame label => StackIndexEmbedding.statement decodedFrameSlots
      (decodedFrameTag.returningStatement .finish (DecodedFrame.m label))
  | .finish => load (fun _ => decodedQueryInitial) halt

/-- A single native computation validates the decoded pair and prepares its directed graph lookups. -/
abbrev steinerUnaryForestDecodedQueriesMachine : FinTM2 where
  K := Fin 10
  k₀ := 0
  k₁ := 6
  Γ _ := DecodedSymbol
  Λ := DecodedQueryLabel
  σ := DecodedQueryRegister
  m := decodedQueryProgram
  main := .header DecodedHeader.main
  initialState := decodedQueryInitial

private def decodedQueryEmpty : DecodedQueryTapes := fun _ => []

private def decodedQueryCfg (label : Option DecodedQueryLabel) (port : Fin 10) (word : List DecodedSymbol) :
    steinerUnaryForestDecodedQueriesMachine.Cfg :=
  ⟨label,decodedQueryInitial,Function.update decodedQueryEmpty port word⟩

private abbrev DecodedQueryRun (a b : steinerUnaryForestDecodedQueriesMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestDecodedQueriesMachine.step a (some b) time

private def decodedQueryThen {a b c : steinerUnaryForestDecodedQueriesMachine.Cfg} {x y : ℕ}
    (first : DecodedQueryRun a b x) (next : DecodedQueryRun b c y) : DecodedQueryRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def decodedQueryWithin {a b : steinerUnaryForestDecodedQueriesMachine.Cfg} {x y : ℕ}
    (run : DecodedQueryRun a b x) (fits : x ≤ y) : DecodedQueryRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem decodedQueryInit (word : List DecodedSymbol) :
    initList steinerUnaryForestDecodedQueriesMachine word =
      decodedQueryCfg (some (.header DecodedHeader.main)) 0 word := by
  apply congrArg (fun tapes : DecodedQueryTapes =>
    (⟨some (.header DecodedHeader.main),decodedQueryInitial,tapes⟩ : steinerUnaryForestDecodedQueriesMachine.Cfg))
  funext port
  fin_cases port <;> rfl

private theorem decodedQueryDone (word : List DecodedSymbol) :
    haltList steinerUnaryForestDecodedQueriesMachine word = decodedQueryCfg none 6 word := by
  apply congrArg (fun tapes : DecodedQueryTapes =>
    (⟨none,decodedQueryInitial,tapes⟩ : steinerUnaryForestDecodedQueriesMachine.Cfg))
  funext port
  fin_cases port <;> rfl

private noncomputable def decodedQueryHeaderRun (left right : SteinerForestRankFields) :
    let input := encodeSteinerUnaryForestArcHeader (left,right)
    let result := steinerUnaryForestArcHeaderAnswer (left,right)
    DecodedQueryRun (decodedQueryCfg (some (.header DecodedHeader.main)) 0 input)
      (decodedQueryCfg (some (.shape DecodedShape.main)) 6 result) (5*input.length+15) := by
  let input := encodeSteinerUnaryForestArcHeader (left,right)
  let result := steinerUnaryForestArcHeaderAnswer (left,right)
  let next := DecodedQueryLabel.shape DecodedShape.main
  have vacant (port : Fin 7) : decodedQueryEmpty (decodedHeaderSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton decodedHeaderSlots decodedHeaderTag next
    decodedQueryEmpty vacant rfl (initList DecodedHeader input) 0 input (.header DecodedHeader.main)
    decodedQueryInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton decodedHeaderSlots decodedHeaderTag next
    decodedQueryEmpty vacant rfl (haltList DecodedHeader result) 6 result next decodedQueryInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run decodedHeaderSlots decodedHeaderTag next decodedQueryEmpty
    (base := DecodedHeader.m) (host := decodedQueryProgram) (fun _ => rfl)
    (steinerUnaryForestArcHeaderMachine_run (left,right))
  rw [first,last] at run
  exact run

private noncomputable def decodedQueryShapeRun (left right : SteinerForestRankFields) :
    let input := steinerUnaryForestArcHeaderAnswer (left,right)
    let result := encodeSteinerUnaryForestArcPath (steinerForestFieldsArcPath left right)
    DecodedQueryRun (decodedQueryCfg (some (.shape DecodedShape.main)) 6 input)
      (decodedQueryCfg (some (.frame DecodedFrame.main)) 9 result) (8*input.length+12) := by
  let input := steinerUnaryForestArcHeaderAnswer (left,right)
  let result := encodeSteinerUnaryForestArcPath (steinerForestFieldsArcPath left right)
  let next := DecodedQueryLabel.frame DecodedFrame.main
  have vacant (port : Fin 10) : decodedQueryEmpty (decodedShapeSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton decodedShapeSlots decodedShapeTag next
    decodedQueryEmpty vacant rfl (initList DecodedShape input) 0 input (.shape DecodedShape.main)
    decodedQueryInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton decodedShapeSlots decodedShapeTag next
    decodedQueryEmpty vacant rfl (haltList DecodedShape result) 9 result next decodedQueryInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run decodedShapeSlots decodedShapeTag next decodedQueryEmpty
    (base := DecodedShape.m) (host := decodedQueryProgram) (fun _ => rfl)
    (steinerUnaryForestArcShapeMachine_run_fields left right)
  rw [first,last] at run
  exact run

private noncomputable def decodedQueryFrameRun (left right : SteinerForestRankFields) :
    let input := encodeSteinerUnaryForestArcPath (steinerForestFieldsArcPath left right)
    let result := steinerUnaryForestDecodedQueriesAnswer (left,right)
    DecodedQueryRun (decodedQueryCfg (some (.frame DecodedFrame.main)) 9 input)
      (decodedQueryCfg (some .finish) 6 result) (22*input.length+15) := by
  let input := encodeSteinerUnaryForestArcPath (steinerForestFieldsArcPath left right)
  let result := steinerUnaryForestDecodedQueriesAnswer (left,right)
  have vacant (port : Fin 9) : decodedQueryEmpty (decodedFrameSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton decodedFrameSlots decodedFrameTag .finish
    decodedQueryEmpty vacant rfl (initList DecodedFrame input) 0 input (.frame DecodedFrame.main)
    decodedQueryInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton decodedFrameSlots decodedFrameTag .finish
    decodedQueryEmpty vacant rfl (haltList DecodedFrame result) 6 result .finish decodedQueryInitial rfl rfl (fun _ => rfl)
  have stage : TM2OutputsInTime DecodedFrame input (some result) (22*input.length+15) :=
    steinerUnaryForestPathFrameMachine_run_fields left right
  have run := StackIndexEmbedding.mountedReturn_run decodedFrameSlots decodedFrameTag .finish decodedQueryEmpty
    (base := DecodedFrame.m) (host := decodedQueryProgram) (fun _ => rfl) stage
  rw [first,last] at run
  exact run

private def decodedQueryFinish (word : List DecodedSymbol) :
    DecodedQueryRun (decodedQueryCfg (some .finish) 6 word) (decodedQueryCfg none 6 word) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

/-- The exact query output is at most linear in the two decoded record words. -/
theorem steinerUnaryForestDecodedQueriesAnswer_length_le (pair : SteinerForestRankFields × SteinerForestRankFields) :
    (steinerUnaryForestDecodedQueriesAnswer pair).length ≤ 6*(encodeSteinerUnaryForestArcHeader pair).length+1 := by
  rcases pair with ⟨left,right⟩
  have h := steinerUnaryForestArcHeaderAnswer_length_le (left,right)
  have s := steinerUnaryForestArcShapeAnswer_length_le (steinerForestArcHeader left right)
  change (encodeSteinerUnaryForestArcPath (steinerForestFieldsArcPath left right)).length ≤
    (steinerUnaryForestArcHeaderAnswer (left,right)).length at s
  have f := steinerUnaryForestPathFrameAnswer_length_le (steinerForestFieldsArcPath left right)
  rw [steinerUnaryForestPathFrameAnswer_fields] at f
  exact f.trans (by omega)

/-- Feed the header and shape directly to the next stage and end with the exact row frame. -/
noncomputable def steinerUnaryForestDecodedQueriesMachine_run (pair : SteinerForestRankFields × SteinerForestRankFields) :
    let input := encodeSteinerUnaryForestArcHeader pair
    TM2OutputsInTime steinerUnaryForestDecodedQueriesMachine input (some (steinerUnaryForestDecodedQueriesAnswer pair))
      (35*input.length+43) := by
  rcases pair with ⟨left,right⟩
  change DecodedQueryRun (initList _ _) (haltList _ _) _
  rw [decodedQueryInit,decodedQueryDone]
  have first := decodedQueryHeaderRun left right
  have second := decodedQueryShapeRun left right
  have third := decodedQueryFrameRun left right
  have final := decodedQueryFinish (steinerUnaryForestDecodedQueriesAnswer (left,right))
  have h := steinerUnaryForestArcHeaderAnswer_length_le (left,right)
  have s := steinerUnaryForestArcShapeAnswer_length_le (steinerForestArcHeader left right)
  change (encodeSteinerUnaryForestArcPath (steinerForestFieldsArcPath left right)).length ≤
    (steinerUnaryForestArcHeaderAnswer (left,right)).length at s
  apply decodedQueryWithin (decodedQueryThen (decodedQueryThen (decodedQueryThen first second) third) final)
  omega

/-- Exact decoded-vertex endpoint generation has a uniform linear transition polynomial. -/
noncomputable def steinerUnaryForestDecodedQueriesMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestArcHeader id steinerUnaryForestDecodedQueriesAnswer where
  tm := steinerUnaryForestDecodedQueriesMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 35*Polynomial.X+Polynomial.C 43
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryForestDecodedQueriesMachine_run input

/-- Every pair of canonical decoded ranks gives the rows specified by its typed forest arc. -/
theorem steinerUnaryForestDecodedQueriesAnswer_index {n h : ℕ}
    (left right : Fin (steinerForestNetworkSize n h)) :
    let arc := ((steinerForestNetworkIndex n h).symm left,(steinerForestNetworkIndex n h).symm right)
    steinerUnaryForestDecodedQueriesAnswer
        (steinerForestRankFields n h left.val,steinerForestRankFields n h right.val) =
      encodeSteinerUnaryForestArcQueryFrame ((forestMetricArcQueries arc).map fun checks =>
        ⟨checks.map fun edge => (edge.1.val,edge.2.val),
          ((forestMetricArcEndpoints arc).1.val,(forestMetricArcEndpoints arc).2.val)⟩) :=
  congrArg encodeSteinerUnaryForestArcQueryFrame (steinerForestRankArcQueryFrame_index left right)

end OnlineReachabilityPreservers
