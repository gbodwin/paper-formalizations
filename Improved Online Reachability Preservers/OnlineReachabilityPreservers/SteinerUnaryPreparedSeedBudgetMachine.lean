import OnlineReachabilityPreservers.SteinerScaledProductMachine
import OnlineReachabilityPreservers.SteinerStackReturn

/-! Form and evaluate the exact seed-budget request from the prepared decoder dimensions. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The graph and height are used upstream to compute these six natural numbers. -/
structure SteinerUnarySeedBudgetFields where
  arcCount : ℕ
  earlyCount : ℕ
  proposalWidth : ℕ
  hubCount : ℕ
  vertexBits : ℕ
  arcBits : ℕ

variable {V : Type*} [Fintype V]

/-- The same decoder dimensions supply both the native budget and the reader. -/
def SteinerUnarySeedBudgetFields.ofDecoderSizes {G : Arcs V} {height width : ℕ}
    (sizes : SteinerSeedDecoderSizes G height width) : SteinerUnarySeedBudgetFields where
  arcCount := sizes.arcCount
  earlyCount := sizes.earlyCount
  proposalWidth := width
  hubCount := sizes.hubCount
  vertexBits := sizes.vertexWidth
  arcBits := sizes.arcWidth

/-- The scaled subtotal uses the early, hub and arc contributions in that order. -/
def SteinerUnarySeedBudgetFields.productRequest (fields : SteinerUnarySeedBudgetFields) : SteinerScaledProductRequest :=
  (fields.arcCount,[(fields.earlyCount,fields.proposalWidth),(fields.hubCount,2*fields.vertexBits),(fields.arcCount,2*fields.arcBits)])

private abbrev BudgetProduct := steinerScaledProductMachine
private instance : Fintype BudgetProduct.Λ := BudgetProduct.ΛFin
private instance : Fintype BudgetProduct.σ := BudgetProduct.σFin

private inductive BudgetField where
  | early | proposal | hub
  deriving DecidableEq

private instance : Fintype BudgetField where
  elems := {.early,.proposal,.hub}
  complete field := by cases field <;> simp

private inductive PreparedBudgetLabel where
  | arcs | copy (field : BudgetField) | width (vertices : Bool) | repeatArcs | restore | compute (label : BudgetProduct.Λ)
  deriving Fintype

private abbrev PreparedBudgetRegister := Option Bool × BudgetProduct.σ
private abbrev PreparedBudgetProgram := StackMachineTag.Program (Fin 6) Bool PreparedBudgetLabel PreparedBudgetRegister

private def preparedBudgetInitial : PreparedBudgetRegister := (none,BudgetProduct.initialState)
private def preparedBudgetNext (label : PreparedBudgetLabel) : PreparedBudgetProgram :=
  load (fun _ => preparedBudgetInitial) (goto fun _ => label)
private def preparedBudgetPop (slot : Fin 6) (code : PreparedBudgetProgram) : PreparedBudgetProgram :=
  pop slot (fun _ seen => (seen,BudgetProduct.initialState)) code
private def preparedBudgetTally (slot : Fin 6) (code : PreparedBudgetProgram) : PreparedBudgetProgram := push slot (fun _ => true) code
private def preparedBudgetField (code : PreparedBudgetProgram) : PreparedBudgetProgram := push 2 (fun _ => false) code

private def preparedBudgetTag : StackMachineTag Bool Bool BudgetProduct.Λ PreparedBudgetLabel BudgetProduct.σ PreparedBudgetRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .compute
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def preparedBudgetStart : PreparedBudgetLabel := .compute BudgetProduct.main

private def preparedBudgetAfter : BudgetField → PreparedBudgetLabel
  | .early => .copy .proposal
  | .proposal => .copy .hub
  | .hub => .width true

private def preparedBudgetProgram : PreparedBudgetLabel → PreparedBudgetProgram
  | .arcs => preparedBudgetPop 0 <| branch (fun r => r.1 == some true)
      (preparedBudgetTally 1 <| preparedBudgetTally 2 (preparedBudgetNext .arcs)) (preparedBudgetField (preparedBudgetNext (.copy .early)))
  | .copy field => preparedBudgetPop 0 <| branch (fun r => r.1 == some true)
      (preparedBudgetTally 2 (preparedBudgetNext (.copy field))) (preparedBudgetField (preparedBudgetNext (preparedBudgetAfter field)))
  | .width vertices => preparedBudgetPop 0 <| branch (fun r => r.1 == some true)
      (preparedBudgetTally 2 <| preparedBudgetTally 2 (preparedBudgetNext (.width vertices)))
      (preparedBudgetField (preparedBudgetNext (if vertices then .repeatArcs else .restore)))
  | .repeatArcs => preparedBudgetPop 1 <| branch (fun r => r.1.isSome)
      (preparedBudgetTally 2 (preparedBudgetNext .repeatArcs)) (preparedBudgetField (preparedBudgetNext (.width false)))
  | .restore => preparedBudgetPop 2 <| branch (fun r => r.1.isSome)
      (push 0 (fun r => r.1.getD false) (preparedBudgetNext .restore)) (preparedBudgetNext preparedBudgetStart)
  | .compute label => preparedBudgetTag.statement (BudgetProduct.m label)

/-- Duplicate the arc count, double the index widths, and evaluate the
resulting scaled sum of products on the same active tape. -/
abbrev steinerUnaryPreparedSeedBudgetMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 4
  Γ _ := Bool
  Λ := PreparedBudgetLabel
  main := .arcs
  σ := PreparedBudgetRegister
  initialState := preparedBudgetInitial
  m := preparedBudgetProgram

private def preparedBudgetTallies (n : ℕ) : List Bool := List.replicate n true

private def preparedBudgetTapes (word archive reversed result : List Bool) : Fin 6 → List Bool :=
  ![word,archive,reversed,[],result,[]]

private def preparedBudgetCfg (label : Option PreparedBudgetLabel) (word archive reversed result : List Bool) :
    steinerUnaryPreparedSeedBudgetMachine.Cfg := ⟨label,preparedBudgetInitial,preparedBudgetTapes word archive reversed result⟩

private abbrev PreparedBudgetRun (a b : steinerUnaryPreparedSeedBudgetMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryPreparedSeedBudgetMachine.step a (some b) time

private def preparedBudgetOne {a b : steinerUnaryPreparedSeedBudgetMachine.Cfg}
    (move : steinerUnaryPreparedSeedBudgetMachine.step a = some b) : PreparedBudgetRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def preparedBudgetThen {a b c : steinerUnaryPreparedSeedBudgetMachine.Cfg} {x y : ℕ}
    (first : PreparedBudgetRun a b x) (second : PreparedBudgetRun b c y) : PreparedBudgetRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def preparedBudgetRelax {a b : steinerUnaryPreparedSeedBudgetMachine.Cfg} {x y : ℕ}
    (run : PreparedBudgetRun a b x) (bound : x ≤ y) : PreparedBudgetRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem preparedBudgetAppend_push (n : ℕ) (tail : List Bool) :
    preparedBudgetTallies n++true::tail = preparedBudgetTallies (n+1)++tail := by
  simp only [preparedBudgetTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

/-- Feed the six fields in order, each followed by one false delimiter. -/
def encodeSteinerUnaryPreparedSeedBudget (fields : SteinerUnarySeedBudgetFields) : List Bool :=
  [fields.arcCount,fields.earlyCount,fields.proposalWidth,fields.hubCount,fields.vertexBits,fields.arcBits].flatMap
    fun n => preparedBudgetTallies n++[false]

/-- The exact scaled product computed by the native budget machine, encoded in unary. -/
def steinerUnaryPreparedSeedBudgetAnswer (fields : SteinerUnarySeedBudgetFields) : List Bool :=
  encodeSteinerUnaryProductCount (steinerScaledProduct fields.productRequest)

private theorem preparedBudgetUpdate0 (word archive reversed result new : List Bool) :
    Function.update (preparedBudgetTapes word archive reversed result) 0 new = preparedBudgetTapes new archive reversed result := by
  funext i
  fin_cases i <;> simp [preparedBudgetTapes,Function.update]

private theorem preparedBudgetUpdate1 (word archive reversed result new : List Bool) :
    Function.update (preparedBudgetTapes word archive reversed result) 1 new = preparedBudgetTapes word new reversed result := by
  funext i
  fin_cases i <;> simp [preparedBudgetTapes,Function.update]

private theorem preparedBudgetUpdate2 (word archive reversed result new : List Bool) :
    Function.update (preparedBudgetTapes word archive reversed result) 2 new = preparedBudgetTapes word archive new result := by
  funext i
  fin_cases i <;> simp [preparedBudgetTapes,Function.update]

private theorem preparedBudgetArcs_push (word archive reversed : List Bool) :
    steinerUnaryPreparedSeedBudgetMachine.step (preparedBudgetCfg (some .arcs) (true::word) archive reversed []) =
      some (preparedBudgetCfg (some .arcs) word (true::archive) (true::reversed) []) := by
  simp only [FinTM2.step,steinerUnaryPreparedSeedBudgetMachine,preparedBudgetCfg,TM2.step,TM2.stepAux,preparedBudgetProgram,
    preparedBudgetPop,preparedBudgetTally,preparedBudgetField,preparedBudgetNext,preparedBudgetUpdate0,preparedBudgetUpdate1,preparedBudgetUpdate2]
  rfl

private theorem preparedBudgetArcs_end (word archive reversed : List Bool) :
    steinerUnaryPreparedSeedBudgetMachine.step (preparedBudgetCfg (some .arcs) (false::word) archive reversed []) =
      some (preparedBudgetCfg (some (.copy .early)) word archive (false::reversed) []) := by
  simp only [FinTM2.step,steinerUnaryPreparedSeedBudgetMachine,preparedBudgetCfg,TM2.step,TM2.stepAux,preparedBudgetProgram,
    preparedBudgetPop,preparedBudgetTally,preparedBudgetField,preparedBudgetNext,preparedBudgetUpdate0,preparedBudgetUpdate1,preparedBudgetUpdate2]
  rfl

private theorem preparedBudgetCopy_push (field : BudgetField) (word archive reversed : List Bool) :
    steinerUnaryPreparedSeedBudgetMachine.step (preparedBudgetCfg (some (.copy field)) (true::word) archive reversed []) =
      some (preparedBudgetCfg (some (.copy field)) word archive (true::reversed) []) := by
  simp only [FinTM2.step,steinerUnaryPreparedSeedBudgetMachine,preparedBudgetCfg,TM2.step,TM2.stepAux,preparedBudgetProgram,
    preparedBudgetPop,preparedBudgetTally,preparedBudgetField,preparedBudgetNext,preparedBudgetUpdate0,preparedBudgetUpdate2]
  rfl

private theorem preparedBudgetCopy_end (field : BudgetField) (word archive reversed : List Bool) :
    steinerUnaryPreparedSeedBudgetMachine.step (preparedBudgetCfg (some (.copy field)) (false::word) archive reversed []) =
      some (preparedBudgetCfg (some (preparedBudgetAfter field)) word archive (false::reversed) []) := by
  simp only [FinTM2.step,steinerUnaryPreparedSeedBudgetMachine,preparedBudgetCfg,TM2.step,TM2.stepAux,preparedBudgetProgram,
    preparedBudgetPop,preparedBudgetTally,preparedBudgetField,preparedBudgetNext,preparedBudgetUpdate0,preparedBudgetUpdate2]
  rfl

private theorem preparedBudgetWidth_push (vertices : Bool) (word archive reversed : List Bool) :
    steinerUnaryPreparedSeedBudgetMachine.step (preparedBudgetCfg (some (.width vertices)) (true::word) archive reversed []) =
      some (preparedBudgetCfg (some (.width vertices)) word archive (true::true::reversed) []) := by
  simp only [FinTM2.step,steinerUnaryPreparedSeedBudgetMachine,preparedBudgetCfg,TM2.step,TM2.stepAux,preparedBudgetProgram,
    preparedBudgetPop,preparedBudgetTally,preparedBudgetField,preparedBudgetNext,preparedBudgetUpdate0,preparedBudgetUpdate2]
  rfl

private theorem preparedBudgetWidth_end (vertices : Bool) (word archive reversed : List Bool) :
    steinerUnaryPreparedSeedBudgetMachine.step (preparedBudgetCfg (some (.width vertices)) (false::word) archive reversed []) =
      some (preparedBudgetCfg (some (if vertices then .repeatArcs else .restore)) word archive (false::reversed) []) := by
  simp only [FinTM2.step,steinerUnaryPreparedSeedBudgetMachine,preparedBudgetCfg,TM2.step,TM2.stepAux,preparedBudgetProgram,
    preparedBudgetPop,preparedBudgetTally,preparedBudgetField,preparedBudgetNext,preparedBudgetUpdate0,preparedBudgetUpdate2]
  rfl

private theorem preparedBudgetRepeat_push (word archive reversed : List Bool) :
    steinerUnaryPreparedSeedBudgetMachine.step (preparedBudgetCfg (some .repeatArcs) word (true::archive) reversed []) =
      some (preparedBudgetCfg (some .repeatArcs) word archive (true::reversed) []) := by
  simp only [FinTM2.step,steinerUnaryPreparedSeedBudgetMachine,preparedBudgetCfg,TM2.step,TM2.stepAux,preparedBudgetProgram,
    preparedBudgetPop,preparedBudgetTally,preparedBudgetField,preparedBudgetNext,preparedBudgetUpdate1,preparedBudgetUpdate2]
  rfl

private theorem preparedBudgetRepeat_end (word reversed : List Bool) :
    steinerUnaryPreparedSeedBudgetMachine.step (preparedBudgetCfg (some .repeatArcs) word [] reversed []) =
      some (preparedBudgetCfg (some (.width false)) word [] (false::reversed) []) := by
  simp only [FinTM2.step,steinerUnaryPreparedSeedBudgetMachine,preparedBudgetCfg,TM2.step,TM2.stepAux,preparedBudgetProgram,
    preparedBudgetPop,preparedBudgetTally,preparedBudgetField,preparedBudgetNext,preparedBudgetUpdate1,preparedBudgetUpdate2]
  rfl

private theorem preparedBudgetRestore_push (symbol : Bool) (word reversed : List Bool) :
    steinerUnaryPreparedSeedBudgetMachine.step (preparedBudgetCfg (some .restore) word [] (symbol::reversed) []) =
      some (preparedBudgetCfg (some .restore) (symbol::word) [] reversed []) := by
  simp only [FinTM2.step,steinerUnaryPreparedSeedBudgetMachine,preparedBudgetCfg,TM2.step,TM2.stepAux,preparedBudgetProgram,
    preparedBudgetPop,preparedBudgetNext,preparedBudgetUpdate2,preparedBudgetUpdate0]
  rfl

private theorem preparedBudgetRestore_end (word : List Bool) :
    steinerUnaryPreparedSeedBudgetMachine.step (preparedBudgetCfg (some .restore) word [] [] []) =
      some (preparedBudgetCfg (some preparedBudgetStart) word [] [] []) := by
  simp only [FinTM2.step,steinerUnaryPreparedSeedBudgetMachine,preparedBudgetCfg,TM2.step,TM2.stepAux,preparedBudgetProgram,
    preparedBudgetPop,preparedBudgetNext,preparedBudgetUpdate2,preparedBudgetUpdate0]
  rfl

private def preparedBudgetArcs (n : ℕ) (word archive reversed : List Bool) :
    PreparedBudgetRun (preparedBudgetCfg (some .arcs) (preparedBudgetTallies n++false::word) archive reversed [])
      (preparedBudgetCfg (some (.copy .early)) word (preparedBudgetTallies n++archive) (false::(preparedBudgetTallies n++reversed)) [])
      (n+1) := by
  induction n generalizing archive reversed with
  | zero => exact preparedBudgetOne (preparedBudgetArcs_end word archive reversed)
  | succ n ih =>
    have run := preparedBudgetThen (preparedBudgetOne (preparedBudgetArcs_push _ archive reversed)) (ih (true::archive) (true::reversed))
    rw [preparedBudgetAppend_push,preparedBudgetAppend_push] at run
    exact preparedBudgetRelax run (by omega)

private def preparedBudgetCopy (field : BudgetField) (n : ℕ) (word archive reversed : List Bool) :
    PreparedBudgetRun (preparedBudgetCfg (some (.copy field)) (preparedBudgetTallies n++false::word) archive reversed [])
      (preparedBudgetCfg (some (preparedBudgetAfter field)) word archive (false::(preparedBudgetTallies n++reversed)) []) (n+1) := by
  induction n generalizing reversed with
  | zero => exact preparedBudgetOne (preparedBudgetCopy_end field word archive reversed)
  | succ n ih =>
    have run := preparedBudgetThen (preparedBudgetOne (preparedBudgetCopy_push field _ archive reversed)) (ih (true::reversed))
    rw [preparedBudgetAppend_push] at run
    exact preparedBudgetRelax run (by omega)

private def preparedBudgetWidth (vertices : Bool) (n : ℕ) (word archive reversed : List Bool) :
    PreparedBudgetRun (preparedBudgetCfg (some (.width vertices)) (preparedBudgetTallies n++false::word) archive reversed [])
      (preparedBudgetCfg (some (if vertices then .repeatArcs else .restore)) word archive (false::(preparedBudgetTallies (2*n)++reversed)) [])
      (n+1) := by
  induction n generalizing reversed with
  | zero => exact preparedBudgetOne (preparedBudgetWidth_end vertices word archive reversed)
  | succ n ih =>
    have run := preparedBudgetThen (preparedBudgetOne (preparedBudgetWidth_push vertices _ archive reversed)) (ih (true::true::reversed))
    rw [preparedBudgetAppend_push,preparedBudgetAppend_push,show 2*n+1+1 = 2*(n+1) by omega] at run
    exact preparedBudgetRelax run (by omega)

private def preparedBudgetRepeat (n : ℕ) (word reversed : List Bool) :
    PreparedBudgetRun (preparedBudgetCfg (some .repeatArcs) word (preparedBudgetTallies n) reversed [])
      (preparedBudgetCfg (some (.width false)) word [] (false::(preparedBudgetTallies n++reversed)) []) (n+1) := by
  induction n generalizing reversed with
  | zero => exact preparedBudgetOne (preparedBudgetRepeat_end word reversed)
  | succ n ih =>
    have run := preparedBudgetThen (preparedBudgetOne (preparedBudgetRepeat_push word _ reversed)) (ih (true::reversed))
    rw [preparedBudgetAppend_push] at run
    exact preparedBudgetRelax run (by omega)

private def preparedBudgetRestore (word reversed : List Bool) :
    PreparedBudgetRun (preparedBudgetCfg (some .restore) word [] reversed [])
      (preparedBudgetCfg (some preparedBudgetStart) (reversed.reverse++word) [] [] []) (reversed.length+1) := by
  induction reversed generalizing word with
  | nil => exact preparedBudgetOne (preparedBudgetRestore_end word)
  | cons symbol rest ih =>
    have run := preparedBudgetThen (preparedBudgetOne (preparedBudgetRestore_push symbol word rest)) (ih (symbol::word))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private def preparedBudgetEmit (n : ℕ) (reversed : List Bool) : List Bool := false::(preparedBudgetTallies n++reversed)

private theorem preparedBudgetEmit_reverse (n : ℕ) (reversed : List Bool) :
    (preparedBudgetEmit n reversed).reverse = reversed.reverse++preparedBudgetTallies n++[false] := by
  simp only [preparedBudgetEmit,List.reverse_cons,List.reverse_append,preparedBudgetTallies,List.reverse_replicate]

private theorem preparedBudgetRawFrame (fields : SteinerUnarySeedBudgetFields) :
    encodeSteinerUnaryPreparedSeedBudget fields =
      preparedBudgetTallies fields.arcCount++false::(preparedBudgetTallies fields.earlyCount++false::
        (preparedBudgetTallies fields.proposalWidth++false::(preparedBudgetTallies fields.hubCount++false::
          (preparedBudgetTallies fields.vertexBits++false::(preparedBudgetTallies fields.arcBits++[false]))))) := by
  change (preparedBudgetTallies fields.arcCount++[false])++((preparedBudgetTallies fields.earlyCount++[false])++
    ((preparedBudgetTallies fields.proposalWidth++[false])++((preparedBudgetTallies fields.hubCount++[false])++
      ((preparedBudgetTallies fields.vertexBits++[false])++((preparedBudgetTallies fields.arcBits++[false])++[]))))) = _
  simp only [List.append_nil,List.append_assoc,List.singleton_append]

private theorem preparedBudgetScaledFrame (fields : SteinerUnarySeedBudgetFields) :
    encodeSteinerScaledProductRequest fields.productRequest =
      preparedBudgetTallies fields.arcCount++false::(preparedBudgetTallies fields.earlyCount++false::
        (preparedBudgetTallies fields.proposalWidth++false::(preparedBudgetTallies fields.hubCount++false::
          (preparedBudgetTallies (2*fields.vertexBits)++false::(preparedBudgetTallies fields.arcCount++false::
            (preparedBudgetTallies (2*fields.arcBits)++[false])))))) := by
  change preparedBudgetTallies fields.arcCount++false::
    ((preparedBudgetTallies fields.earlyCount++false::(preparedBudgetTallies fields.proposalWidth++[false]))++
      ((preparedBudgetTallies fields.hubCount++false::(preparedBudgetTallies (2*fields.vertexBits)++[false]))++
        ((preparedBudgetTallies fields.arcCount++false::(preparedBudgetTallies (2*fields.arcBits)++[false]))++[]))) = _
  simp only [List.append_nil,List.nil_append,List.append_assoc,List.cons_append]

private theorem preparedBudgetRawLength (fields : SteinerUnarySeedBudgetFields) :
    (encodeSteinerUnaryPreparedSeedBudget fields).length =
      fields.arcCount+fields.earlyCount+fields.proposalWidth+fields.hubCount+fields.vertexBits+fields.arcBits+6 := by
  rw [preparedBudgetRawFrame]
  simp only [preparedBudgetTallies,List.length_append,List.length_cons,List.length_replicate,List.length_nil]
  omega

private theorem preparedBudgetScaledLength (fields : SteinerUnarySeedBudgetFields) :
    (encodeSteinerScaledProductRequest fields.productRequest).length =
      2*fields.arcCount+fields.earlyCount+fields.proposalWidth+fields.hubCount+2*fields.vertexBits+2*fields.arcBits+7 := by
  rw [preparedBudgetScaledFrame]
  simp only [preparedBudgetTallies,List.length_append,List.length_cons,List.length_replicate,List.length_nil]
  omega

/-- The assembled request has at most twice the original framed length. -/
theorem steinerUnaryPreparedSeedBudgetFrame_length_le (fields : SteinerUnarySeedBudgetFields) :
    (encodeSteinerScaledProductRequest fields.productRequest).length ≤ 2*(encodeSteinerUnaryPreparedSeedBudget fields).length := by
  rw [preparedBudgetScaledLength,preparedBudgetRawLength]
  omega

private def preparedBudgetFrameRun (fields : SteinerUnarySeedBudgetFields) :
    let word := encodeSteinerUnaryPreparedSeedBudget fields
    let output := encodeSteinerScaledProductRequest fields.productRequest
    PreparedBudgetRun (preparedBudgetCfg (some .arcs) word [] [] [])
      (preparedBudgetCfg (some preparedBudgetStart) output [] [] []) (4*word.length+2) := by
  let m := fields.arcCount
  let e := fields.earlyCount
  let w := fields.proposalWidth
  let u := fields.hubCount
  let v := fields.vertexBits
  let a := fields.arcBits
  let rawA := preparedBudgetTallies a++[false]
  let rawV := preparedBudgetTallies v++false::rawA
  let rawU := preparedBudgetTallies u++false::rawV
  let rawW := preparedBudgetTallies w++false::rawU
  let rawE := preparedBudgetTallies e++false::rawW
  let revM := preparedBudgetEmit m []
  let revE := preparedBudgetEmit e revM
  let revW := preparedBudgetEmit w revE
  let revU := preparedBudgetEmit u revW
  let revV := preparedBudgetEmit (2*v) revU
  let revM₂ := preparedBudgetEmit m revV
  let revA := preparedBudgetEmit (2*a) revM₂
  have arcs := preparedBudgetArcs m rawE [] []
  rw [show preparedBudgetTallies m++[] = preparedBudgetTallies m from List.append_nil _] at arcs
  have archived : false::preparedBudgetTallies m = revM := by
    simp only [revM,preparedBudgetEmit,List.append_nil]
  rw [archived] at arcs
  have early := preparedBudgetCopy .early e rawW (preparedBudgetTallies m) revM
  have proposal := preparedBudgetCopy .proposal w rawU (preparedBudgetTallies m) revE
  have hub := preparedBudgetCopy .hub u rawV (preparedBudgetTallies m) revW
  have vertex := preparedBudgetWidth true v rawA (preparedBudgetTallies m) revU
  have secondArcs := preparedBudgetRepeat m rawA revV
  have arcWidth := preparedBudgetWidth false a [] [] revM₂
  have rawArc : preparedBudgetTallies a++false::[] = rawA := rfl
  rw [rawArc] at arcWidth
  let output := encodeSteinerScaledProductRequest fields.productRequest
  have ordered : revA.reverse = output := by
    dsimp only [revA,revM₂,revV,revU,revW,revE,revM,output]
    rw [preparedBudgetScaledFrame]
    simp only [preparedBudgetEmit_reverse,List.reverse_nil,List.nil_append,List.append_assoc,List.cons_append,m,e,w,u,v,a]
  have length : revA.length = output.length := by simpa only [List.length_reverse] using congrArg List.length ordered
  have restore := preparedBudgetRestore [] revA
  rw [ordered,List.append_nil,length] at restore
  have copies := preparedBudgetThen (preparedBudgetThen (preparedBudgetThen arcs early) proposal) hub
  have widths := preparedBudgetThen (preparedBudgetThen vertex secondArcs) arcWidth
  have run := preparedBudgetThen (preparedBudgetThen copies widths) restore
  let X := (encodeSteinerUnaryPreparedSeedBudget fields).length
  change PreparedBudgetRun (preparedBudgetCfg (some .arcs) (encodeSteinerUnaryPreparedSeedBudget fields) [] [] [])
    (preparedBudgetCfg (some preparedBudgetStart) output [] [] []) (4*X+2)
  rw [preparedBudgetRawFrame]
  refine preparedBudgetRelax run ?_
  have x : X = fields.arcCount+fields.earlyCount+fields.proposalWidth+fields.hubCount+fields.vertexBits+fields.arcBits+6 :=
    preparedBudgetRawLength fields
  have fit : output.length ≤ 2*X := steinerUnaryPreparedSeedBudgetFrame_length_le fields
  change (m+1+(e+1)+(w+1)+(u+1))+(v+1+(m+1)+(a+1))+(output.length+1) ≤ 4*X+2
  dsimp only [output,m,e,w,u,v,a] at *
  omega

private theorem preparedBudgetProductStep {a b : BudgetProduct.Cfg} (move : BudgetProduct.step a = some b) :
    steinerUnaryPreparedSeedBudgetMachine.step (preparedBudgetTag.configuration a) = some (preparedBudgetTag.configuration b) := by
  have tagged := preparedBudgetTag.step_embedded (base := BudgetProduct.m) (host := preparedBudgetProgram) (fun _ => rfl) a
  change TM2.step BudgetProduct.m a = some b at move
  rw [move] at tagged
  exact tagged

private theorem preparedBudgetProductInit (word : List Bool) :
    preparedBudgetTag.configuration (initList BudgetProduct word) =
      preparedBudgetCfg (some preparedBudgetStart) word [] [] [] := by
  apply congrArg (fun tapes : Fin 6 → List Bool =>
    (⟨some preparedBudgetStart,preparedBudgetInitial,tapes⟩ : steinerUnaryPreparedSeedBudgetMachine.Cfg))
  funext i
  change ((initList BudgetProduct word).stk i).map id = _
  rw [List.map_id]
  fin_cases i <;> rfl

private theorem preparedBudgetProductHalt (word : List Bool) :
    preparedBudgetTag.configuration (haltList BudgetProduct word) = preparedBudgetCfg none [] [] [] word := by
  apply congrArg (fun tapes : Fin 6 → List Bool =>
    (⟨none,preparedBudgetInitial,tapes⟩ : steinerUnaryPreparedSeedBudgetMachine.Cfg))
  funext i
  change ((haltList BudgetProduct word).stk i).map id = _
  rw [List.map_id]
  fin_cases i <;> rfl

private def preparedBudgetScaledTime (Y : ℕ) := Y^3+7*Y^2+19*Y+12

private def preparedBudgetCompute (request : SteinerScaledProductRequest) :
    let word := encodeSteinerScaledProductRequest request
    PreparedBudgetRun (preparedBudgetCfg (some preparedBudgetStart) word [] [] [])
      (preparedBudgetCfg none [] [] [] (encodeSteinerUnaryProductCount (steinerScaledProduct request)))
      (preparedBudgetScaledTime word.length) := by
  let run := steinerScaledProductMachine_run request
  have moved := iterate_map_some preparedBudgetTag.configuration (fun move => preparedBudgetProductStep move) run.steps run.evals_in_steps
  rw [preparedBudgetProductInit,preparedBudgetProductHalt] at moved
  exact ⟨⟨run.steps,moved⟩,run.steps_le_m.trans (steinerScaledProductSteps_le request)⟩

/-- A linear framing stage precedes the scaled product on at most twice the input length. -/
def steinerUnaryPreparedSeedBudgetTime (X : ℕ) : ℕ := 4*X+2+preparedBudgetScaledTime (2*X)

private theorem preparedBudgetInit (word : List Bool) :
    initList steinerUnaryPreparedSeedBudgetMachine word = preparedBudgetCfg (some .arcs) word [] [] [] := by
  apply congrArg (fun tapes : Fin 6 → List Bool =>
    (⟨some .arcs,preparedBudgetInitial,tapes⟩ : steinerUnaryPreparedSeedBudgetMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem preparedBudgetHalt (word : List Bool) :
    haltList steinerUnaryPreparedSeedBudgetMachine word = preparedBudgetCfg none [] [] [] word := by
  apply congrArg (fun tapes : Fin 6 → List Bool =>
    (⟨none,preparedBudgetInitial,tapes⟩ : steinerUnaryPreparedSeedBudgetMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The six prepared dimensions give the exact native scaled subtotal times the arc count. -/
def steinerUnaryPreparedSeedBudgetMachine_run (fields : SteinerUnarySeedBudgetFields) :
    let word := encodeSteinerUnaryPreparedSeedBudget fields
    TM2OutputsInTime steinerUnaryPreparedSeedBudgetMachine word (some (steinerUnaryPreparedSeedBudgetAnswer fields))
      (steinerUnaryPreparedSeedBudgetTime word.length) := by
  let X := (encodeSteinerUnaryPreparedSeedBudget fields).length
  let Y := (encodeSteinerScaledProductRequest fields.productRequest).length
  have frame := preparedBudgetFrameRun fields
  have compute := preparedBudgetCompute fields.productRequest
  have run := preparedBudgetThen frame compute
  change PreparedBudgetRun (initList steinerUnaryPreparedSeedBudgetMachine (encodeSteinerUnaryPreparedSeedBudget fields))
    (haltList steinerUnaryPreparedSeedBudgetMachine (steinerUnaryPreparedSeedBudgetAnswer fields)) (steinerUnaryPreparedSeedBudgetTime X)
  rw [preparedBudgetInit,preparedBudgetHalt]
  refine preparedBudgetRelax run ?_
  have yLe : Y ≤ 2*X := steinerUnaryPreparedSeedBudgetFrame_length_le fields
  have pow₂ := Nat.pow_le_pow_left yLe 2
  have pow₃ := Nat.pow_le_pow_left yLe 3
  change 4*X+2+preparedBudgetScaledTime Y ≤ steinerUnaryPreparedSeedBudgetTime X
  unfold steinerUnaryPreparedSeedBudgetTime preparedBudgetScaledTime
  omega

/-- Polynomial certification from the six prepared unary decoder dimensions. -/
noncomputable def steinerUnaryPreparedSeedBudgetMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryPreparedSeedBudget id steinerUnaryPreparedSeedBudgetAnswer where
  tm := steinerUnaryPreparedSeedBudgetMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let Y := Polynomial.C 2*X
    Polynomial.C 4*X+Polynomial.C 2+(Y^3+Polynomial.C 7*Y^2+Polynomial.C 19*Y+Polynomial.C 12)
  outputsFun fields := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,steinerUnaryPreparedSeedBudgetTime,preparedBudgetScaledTime] using steinerUnaryPreparedSeedBudgetMachine_run fields

/-- For the source decoder dimensions the native output is the algorithm's exact fair-bit budget. -/
def steinerUnaryPreparedSeedBudgetMachine_source [LinearOrder V] {G : Arcs V} {height width : ℕ}
    (sizes : SteinerSeedDecoderSizes G height width) (width_eq : width = (forestScale G height).log2+1) :
    let fields := SteinerUnarySeedBudgetFields.ofDecoderSizes sizes
    let word := encodeSteinerUnaryPreparedSeedBudget fields
    TM2OutputsInTime steinerUnaryPreparedSeedBudgetMachine word (some (encodeSteinerUnaryProductCount (steinerBitBudget G height)))
      (steinerUnaryPreparedSeedBudgetTime word.length) := by
  let fields := SteinerUnarySeedBudgetFields.ofDecoderSizes sizes
  have value : steinerScaledProduct fields.productRequest = steinerBitBudget G height :=
    (steinerSeedBudgetProductRequest_eq sizes).trans (steinerBitBudgetFromDecoderSizes_eq width_eq sizes)
  have answer : steinerUnaryPreparedSeedBudgetAnswer fields = encodeSteinerUnaryProductCount (steinerBitBudget G height) :=
    congrArg encodeSteinerUnaryProductCount value
  rw [← answer]
  exact steinerUnaryPreparedSeedBudgetMachine_run fields

/-- Evaluation gives the explicit bound for the two native stages. -/
theorem steinerUnaryPreparedSeedBudgetTime_eval (X : ℕ) :
    steinerUnaryPreparedSeedBudgetMachine_polytime.time.eval X = steinerUnaryPreparedSeedBudgetTime X := by
  simp only [steinerUnaryPreparedSeedBudgetMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,steinerUnaryPreparedSeedBudgetTime,preparedBudgetScaledTime]

/-- The native budget bound is monotone in the six-field input length. -/
theorem steinerUnaryPreparedSeedBudgetTime_mono : Monotone steinerUnaryPreparedSeedBudgetTime := by
  intro a b bound
  dsimp only [steinerUnaryPreparedSeedBudgetTime,preparedBudgetScaledTime]
  gcongr

end OnlineReachabilityPreservers
