import OnlineReachabilityPreservers.SteinerUnaryGraphHopCodesMachine
import OnlineReachabilityPreservers.SteinerHeightForest

/-! Reverse each original unary arc without reordering the arc rows. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ReverseGraphSymbol := SteinerUnaryCappedRowsSymbol
private abbrev ReverseGraphRegister := Option ReverseGraphSymbol

private inductive ReverseGraphLabel where
  | count | first | second | emit | finish
  deriving DecidableEq

private instance : Fintype ReverseGraphLabel where
  elems := {.count,.first,.second,.emit,.finish}
  complete label := by cases label <;> decide

private abbrev ReverseGraphProgram := StackMachineTag.Program (Fin 3) ReverseGraphSymbol ReverseGraphLabel ReverseGraphRegister

private def reverseGraphTally : ReverseGraphSymbol := Sum.inr (some true)
private def reverseGraphField : ReverseGraphSymbol := Sum.inr none
private def reverseGraphTallies (n : ℕ) : List ReverseGraphSymbol := List.replicate n reverseGraphTally

private def reverseGraphNext (label : ReverseGraphLabel) : ReverseGraphProgram := load (fun _ => none) (goto fun _ => label)
private def reverseGraphPop (slot : Fin 3) (code : ReverseGraphProgram) : ReverseGraphProgram :=
  pop slot (fun _ seen => seen) code
private def reverseGraphSeen (seen : ReverseGraphRegister) : ReverseGraphSymbol := seen.getD reverseGraphField

private def reverseGraphProgram : ReverseGraphLabel → ReverseGraphProgram
  | .count => reverseGraphPop 0 <| branch (· == some reverseGraphTally)
      (push 2 (fun _ => reverseGraphTally) (reverseGraphNext .count))
      (push 2 (fun _ => reverseGraphField) (reverseGraphNext .first))
  | .first => reverseGraphPop 0 <| branch Option.isSome
      (branch (· == some reverseGraphField) (reverseGraphNext .second)
        (push 1 (fun _ => reverseGraphTally) (reverseGraphNext .first)))
      (reverseGraphNext .finish)
  | .second => reverseGraphPop 0 <| branch (· == some reverseGraphTally)
      (push 2 (fun _ => reverseGraphTally) (reverseGraphNext .second))
      (push 2 (fun _ => reverseGraphField) (reverseGraphNext .emit))
  | .emit => reverseGraphPop 1 <| branch Option.isSome
      (push 2 (fun _ => reverseGraphTally) (reverseGraphNext .emit))
      (push 2 (fun _ => reverseGraphField) (reverseGraphNext .first))
  | .finish => reverseGraphPop 2 <| branch Option.isSome
      (push 0 reverseGraphSeen (reverseGraphNext .finish)) (load (fun _ => none) halt)

/-- Keep the count and swap the two unary fields in each arc,
preserving the order and multiplicity of all arc rows. -/
abbrev steinerUnaryReverseGraphMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := ReverseGraphSymbol
  Λ := ReverseGraphLabel
  main := .count
  σ := ReverseGraphRegister
  initialState := none
  m := reverseGraphProgram

private def reverseGraphTapes (word saved out : List ReverseGraphSymbol) : Fin 3 → List ReverseGraphSymbol :=
  ![word,saved,out]

private def reverseGraphCfg (label : Option ReverseGraphLabel) (word saved out : List ReverseGraphSymbol) :
    steinerUnaryReverseGraphMachine.Cfg := ⟨label,none,reverseGraphTapes word saved out⟩

private theorem reverseGraphUpdate0 (i s o word : List ReverseGraphSymbol) :
    Function.update (reverseGraphTapes i s o) 0 word = reverseGraphTapes word s o := by
  funext k
  fin_cases k <;> simp [reverseGraphTapes,Function.update]

private theorem reverseGraphUpdate1 (i s o word : List ReverseGraphSymbol) :
    Function.update (reverseGraphTapes i s o) 1 word = reverseGraphTapes i word o := by
  funext k
  fin_cases k <;> simp [reverseGraphTapes,Function.update]

private theorem reverseGraphUpdate2 (i s o word : List ReverseGraphSymbol) :
    Function.update (reverseGraphTapes i s o) 2 word = reverseGraphTapes i s word := by
  funext k
  fin_cases k <;> simp [reverseGraphTapes,Function.update]

private abbrev ReverseGraphRun (a b : steinerUnaryReverseGraphMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryReverseGraphMachine.step a (some b) time

private def reverseGraphOne {a b : steinerUnaryReverseGraphMachine.Cfg}
    (move : steinerUnaryReverseGraphMachine.step a = some b) : ReverseGraphRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def reverseGraphThen {a b c : steinerUnaryReverseGraphMachine.Cfg} {x y : ℕ}
    (first : ReverseGraphRun a b x) (second : ReverseGraphRun b c y) : ReverseGraphRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def reverseGraphRelax {a b : steinerUnaryReverseGraphMachine.Cfg} {x y : ℕ}
    (run : ReverseGraphRun a b x) (bound : x ≤ y) : ReverseGraphRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem reverseGraphReplicate_push (n : ℕ) (word : List ReverseGraphSymbol) :
    reverseGraphTallies n++reverseGraphTally::word = reverseGraphTallies (n+1)++word := by
  simp only [reverseGraphTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem reverseGraphCount_push (word out : List ReverseGraphSymbol) :
    steinerUnaryReverseGraphMachine.step (reverseGraphCfg (some .count) (reverseGraphTally::word) [] out) =
      some (reverseGraphCfg (some .count) word [] (reverseGraphTally::out)) := by
  simp only [FinTM2.step,steinerUnaryReverseGraphMachine,reverseGraphCfg,Turing.TM2.step,Turing.TM2.stepAux,
    reverseGraphProgram,reverseGraphPop,reverseGraphNext,reverseGraphUpdate0,reverseGraphUpdate2]
  rfl

private theorem reverseGraphCount_end (word out : List ReverseGraphSymbol) :
    steinerUnaryReverseGraphMachine.step (reverseGraphCfg (some .count) (reverseGraphField::word) [] out) =
      some (reverseGraphCfg (some .first) word [] (reverseGraphField::out)) := by
  simp only [FinTM2.step,steinerUnaryReverseGraphMachine,reverseGraphCfg,Turing.TM2.step,Turing.TM2.stepAux,
    reverseGraphProgram,reverseGraphPop,reverseGraphNext,reverseGraphUpdate0,reverseGraphUpdate2]
  rfl

private def reverseGraphCount (n : ℕ) (word out : List ReverseGraphSymbol) :
    ReverseGraphRun (reverseGraphCfg (some .count) (reverseGraphTallies n++reverseGraphField::word) [] out)
      (reverseGraphCfg (some .first) word [] (reverseGraphField::(reverseGraphTallies n++out))) (n+1) := by
  induction n generalizing out with
  | zero => exact reverseGraphOne (reverseGraphCount_end word out)
  | succ n ih =>
    have run := reverseGraphThen (reverseGraphOne (reverseGraphCount_push _ out)) (ih (reverseGraphTally::out))
    rw [reverseGraphReplicate_push] at run
    exact reverseGraphRelax run (by omega)

private theorem reverseGraphFirst_push (word saved out : List ReverseGraphSymbol) :
    steinerUnaryReverseGraphMachine.step (reverseGraphCfg (some .first) (reverseGraphTally::word) saved out) =
      some (reverseGraphCfg (some .first) word (reverseGraphTally::saved) out) := by
  simp only [FinTM2.step,steinerUnaryReverseGraphMachine,reverseGraphCfg,Turing.TM2.step,Turing.TM2.stepAux,
    reverseGraphProgram,reverseGraphPop,reverseGraphNext,reverseGraphUpdate0,reverseGraphUpdate1]
  rfl

private theorem reverseGraphFirst_end (word saved out : List ReverseGraphSymbol) :
    steinerUnaryReverseGraphMachine.step (reverseGraphCfg (some .first) (reverseGraphField::word) saved out) =
      some (reverseGraphCfg (some .second) word saved out) := by
  simp only [FinTM2.step,steinerUnaryReverseGraphMachine,reverseGraphCfg,Turing.TM2.step,Turing.TM2.stepAux,
    reverseGraphProgram,reverseGraphPop,reverseGraphNext,reverseGraphUpdate0,reverseGraphUpdate1]
  rfl

private def reverseGraphFirst (n : ℕ) (word saved out : List ReverseGraphSymbol) :
    ReverseGraphRun (reverseGraphCfg (some .first) (reverseGraphTallies n++reverseGraphField::word) saved out)
      (reverseGraphCfg (some .second) word (reverseGraphTallies n++saved) out) (n+1) := by
  induction n generalizing saved with
  | zero => exact reverseGraphOne (reverseGraphFirst_end word saved out)
  | succ n ih =>
    have run := reverseGraphThen (reverseGraphOne (reverseGraphFirst_push _ saved out)) (ih (reverseGraphTally::saved))
    rw [reverseGraphReplicate_push] at run
    exact reverseGraphRelax run (by omega)

private theorem reverseGraphSecond_push (word saved out : List ReverseGraphSymbol) :
    steinerUnaryReverseGraphMachine.step (reverseGraphCfg (some .second) (reverseGraphTally::word) saved out) =
      some (reverseGraphCfg (some .second) word saved (reverseGraphTally::out)) := by
  simp only [FinTM2.step,steinerUnaryReverseGraphMachine,reverseGraphCfg,Turing.TM2.step,Turing.TM2.stepAux,
    reverseGraphProgram,reverseGraphPop,reverseGraphNext,reverseGraphUpdate0,reverseGraphUpdate2]
  rfl

private theorem reverseGraphSecond_end (word saved out : List ReverseGraphSymbol) :
    steinerUnaryReverseGraphMachine.step (reverseGraphCfg (some .second) (reverseGraphField::word) saved out) =
      some (reverseGraphCfg (some .emit) word saved (reverseGraphField::out)) := by
  simp only [FinTM2.step,steinerUnaryReverseGraphMachine,reverseGraphCfg,Turing.TM2.step,Turing.TM2.stepAux,
    reverseGraphProgram,reverseGraphPop,reverseGraphNext,reverseGraphUpdate0,reverseGraphUpdate2]
  rfl

private def reverseGraphSecond (n : ℕ) (word saved out : List ReverseGraphSymbol) :
    ReverseGraphRun (reverseGraphCfg (some .second) (reverseGraphTallies n++reverseGraphField::word) saved out)
      (reverseGraphCfg (some .emit) word saved (reverseGraphField::(reverseGraphTallies n++out))) (n+1) := by
  induction n generalizing out with
  | zero => exact reverseGraphOne (reverseGraphSecond_end word saved out)
  | succ n ih =>
    have run := reverseGraphThen (reverseGraphOne (reverseGraphSecond_push _ saved out)) (ih (reverseGraphTally::out))
    rw [reverseGraphReplicate_push] at run
    exact reverseGraphRelax run (by omega)

private theorem reverseGraphEmit_push (word saved out : List ReverseGraphSymbol) :
    steinerUnaryReverseGraphMachine.step (reverseGraphCfg (some .emit) word (reverseGraphTally::saved) out) =
      some (reverseGraphCfg (some .emit) word saved (reverseGraphTally::out)) := by
  simp only [FinTM2.step,steinerUnaryReverseGraphMachine,reverseGraphCfg,Turing.TM2.step,Turing.TM2.stepAux,
    reverseGraphProgram,reverseGraphPop,reverseGraphNext,reverseGraphUpdate1,reverseGraphUpdate2]
  rfl

private theorem reverseGraphEmit_end (word out : List ReverseGraphSymbol) :
    steinerUnaryReverseGraphMachine.step (reverseGraphCfg (some .emit) word [] out) =
      some (reverseGraphCfg (some .first) word [] (reverseGraphField::out)) := by
  simp only [FinTM2.step,steinerUnaryReverseGraphMachine,reverseGraphCfg,Turing.TM2.step,Turing.TM2.stepAux,
    reverseGraphProgram,reverseGraphPop,reverseGraphNext,reverseGraphUpdate1,reverseGraphUpdate2]
  rfl

private def reverseGraphEmit (n : ℕ) (word out : List ReverseGraphSymbol) :
    ReverseGraphRun (reverseGraphCfg (some .emit) word (reverseGraphTallies n) out)
      (reverseGraphCfg (some .first) word [] (reverseGraphField::(reverseGraphTallies n++out))) (n+1) := by
  induction n generalizing out with
  | zero => exact reverseGraphOne (reverseGraphEmit_end word out)
  | succ n ih =>
    have run := reverseGraphThen (reverseGraphOne (reverseGraphEmit_push word _ out)) (ih (reverseGraphTally::out))
    rw [reverseGraphReplicate_push] at run
    exact reverseGraphRelax run (by omega)

private theorem reverseGraphFirst_eof (out : List ReverseGraphSymbol) :
    steinerUnaryReverseGraphMachine.step (reverseGraphCfg (some .first) [] [] out) =
      some (reverseGraphCfg (some .finish) [] [] out) := by
  simp only [FinTM2.step,steinerUnaryReverseGraphMachine,reverseGraphCfg,Turing.TM2.step,Turing.TM2.stepAux,
    reverseGraphProgram,reverseGraphPop,reverseGraphNext,reverseGraphUpdate0]
  rfl

private def reverseGraphRows (rows : List (ℕ × ℕ)) : List ReverseGraphSymbol :=
  (encodeSteinerUnaryArcRows rows).map Sum.inr

private theorem reverseGraphRows_cons (u v : ℕ) (rows : List (ℕ × ℕ)) :
    reverseGraphRows ((u,v)::rows) =
      reverseGraphTallies u++reverseGraphField::(reverseGraphTallies v++reverseGraphField::reverseGraphRows rows) := by
  simp only [reverseGraphRows,encodeSteinerUnaryArcRows_cons,List.map_append,List.map_replicate,List.map_cons,
    reverseGraphTallies,reverseGraphTally,reverseGraphField]

private theorem reverseGraphRows_length_swap (rows : List (ℕ × ℕ)) :
    (reverseGraphRows (rows.map Prod.swap)).length = (reverseGraphRows rows).length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨u,v⟩
    simp only [List.map_cons,Prod.swap_prod_mk,reverseGraphRows_cons,List.length_append,List.length_cons,
      reverseGraphTallies,List.length_replicate,ih]
    omega

private def reverseGraphAllRows (rows : List (ℕ × ℕ)) (out : List ReverseGraphSymbol) :
    ReverseGraphRun (reverseGraphCfg (some .first) (reverseGraphRows rows) [] out)
      (reverseGraphCfg (some .finish) [] [] ((reverseGraphRows (rows.map Prod.swap)).reverse++out))
      (2*(reverseGraphRows rows).length+1) := by
  induction rows generalizing out with
  | nil => exact reverseGraphOne (reverseGraphFirst_eof out)
  | cons row rows ih =>
    rcases row with ⟨u,v⟩
    let tail := reverseGraphRows rows
    let y := reverseGraphField::(reverseGraphTallies u++reverseGraphField::(reverseGraphTallies v++out))
    have first := reverseGraphFirst u (reverseGraphTallies v++reverseGraphField::tail) [] out
    rw [List.append_nil] at first
    have second := reverseGraphSecond v tail (reverseGraphTallies u) out
    have emitted := reverseGraphEmit u tail (reverseGraphField::(reverseGraphTallies v++out))
    have run := reverseGraphThen (reverseGraphThen (reverseGraphThen first second) emitted) (ih y)
    rw [List.map_cons,Prod.swap_prod_mk,reverseGraphRows_cons,reverseGraphRows_cons]
    simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,List.reverse_replicate,
      reverseGraphTallies,List.length_append,List.length_cons,List.length_replicate,List.nil_append]
    refine reverseGraphRelax run ?_
    omega

private theorem reverseGraphFinish_push (symbol : ReverseGraphSymbol) (word out : List ReverseGraphSymbol) :
    steinerUnaryReverseGraphMachine.step (reverseGraphCfg (some .finish) word [] (symbol::out)) =
      some (reverseGraphCfg (some .finish) (symbol::word) [] out) := by
  simp only [FinTM2.step,steinerUnaryReverseGraphMachine,reverseGraphCfg,Turing.TM2.step,Turing.TM2.stepAux,
    reverseGraphProgram,reverseGraphPop,reverseGraphNext,reverseGraphSeen,reverseGraphUpdate0,reverseGraphUpdate2]
  rfl

private theorem reverseGraphFinish_end (word : List ReverseGraphSymbol) :
    steinerUnaryReverseGraphMachine.step (reverseGraphCfg (some .finish) word [] []) =
      some (reverseGraphCfg none word [] []) := by
  simp only [FinTM2.step,steinerUnaryReverseGraphMachine,reverseGraphCfg,Turing.TM2.step,Turing.TM2.stepAux,
    reverseGraphProgram,reverseGraphPop,reverseGraphUpdate2]
  rfl

private def reverseGraphFinish (word out : List ReverseGraphSymbol) :
    ReverseGraphRun (reverseGraphCfg (some .finish) word [] out) (reverseGraphCfg none (out.reverse++word) [] [])
      (out.length+1) := by
  induction out generalizing word with
  | nil => exact reverseGraphOne (reverseGraphFinish_end word)
  | cons symbol out ih =>
    have run := reverseGraphThen (reverseGraphOne (reverseGraphFinish_push symbol word out)) (ih (symbol::word))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

/-- The vertex count and the original unary graph in the sum alphabet. -/
def encodeSteinerUnaryReverseGraph (request : SteinerUnaryGraphQueryFrame) : List SteinerUnaryCappedRowsSymbol :=
  (encodeSteinerUnaryGraphQueryFrame request).map Sum.inr

/-- Keep the count and swap every row's endpoints. -/
def steinerUnaryReverseGraphAnswer (request : SteinerUnaryGraphQueryFrame) : List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryReverseGraph (request.1,request.2.map Prod.swap)

private theorem reverseGraphInput_eq (n : ℕ) (rows : List (ℕ × ℕ)) :
    encodeSteinerUnaryReverseGraph (n,rows) = reverseGraphTallies n++reverseGraphField::reverseGraphRows rows := by
  simp only [encodeSteinerUnaryReverseGraph,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
    List.map_append,List.map_replicate,List.map_cons,reverseGraphTallies,reverseGraphTally,reverseGraphField,reverseGraphRows]

/-- Reversal preserves the encoded graph length. -/
theorem steinerUnaryReverseGraphAnswer_length (request : SteinerUnaryGraphQueryFrame) :
    (steinerUnaryReverseGraphAnswer request).length = (encodeSteinerUnaryReverseGraph request).length := by
  rcases request with ⟨n,rows⟩
  simp only [steinerUnaryReverseGraphAnswer,reverseGraphInput_eq,List.length_append,List.length_cons,reverseGraphRows_length_swap]

private theorem reverseGraph_init (word : List ReverseGraphSymbol) :
    initList steinerUnaryReverseGraphMachine word = reverseGraphCfg (some .count) word [] [] := by
  apply congrArg (fun tapes : Fin 3 → List ReverseGraphSymbol =>
    (⟨some .count,none,tapes⟩ : steinerUnaryReverseGraphMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem reverseGraph_halt (word : List ReverseGraphSymbol) :
    haltList steinerUnaryReverseGraphMachine word = reverseGraphCfg none word [] [] := by
  apply congrArg (fun tapes : Fin 3 → List ReverseGraphSymbol =>
    (⟨none,none,tapes⟩ : steinerUnaryReverseGraphMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The native rowwise reversal uses linear transitions in the framed graph. -/
def steinerUnaryReverseGraphMachine_run (request : SteinerUnaryGraphQueryFrame) :
    let input := encodeSteinerUnaryReverseGraph request
    TM2OutputsInTime steinerUnaryReverseGraphMachine input (some (steinerUnaryReverseGraphAnswer request)) (3*input.length+2) := by
  rcases request with ⟨n,rows⟩
  let input := encodeSteinerUnaryReverseGraph (n,rows)
  let answer := steinerUnaryReverseGraphAnswer (n,rows)
  have loaded := reverseGraphCount n (reverseGraphRows rows) []
  rw [List.append_nil,← reverseGraphInput_eq] at loaded
  have counted := reverseGraphAllRows rows (reverseGraphField::reverseGraphTallies n)
  have shape : (reverseGraphRows (rows.map Prod.swap)).reverse++reverseGraphField::reverseGraphTallies n = answer.reverse := by
    simp only [answer,steinerUnaryReverseGraphAnswer,reverseGraphInput_eq,List.reverse_append,List.reverse_cons,
      List.append_assoc,List.cons_append,reverseGraphTallies,List.reverse_replicate,List.nil_append]
  rw [shape] at counted
  have final := reverseGraphFinish [] answer.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at final
  have run := reverseGraphThen (reverseGraphThen loaded counted) final
  change ReverseGraphRun (initList steinerUnaryReverseGraphMachine input) (haltList steinerUnaryReverseGraphMachine answer) _
  rw [reverseGraph_init,reverseGraph_halt]
  refine reverseGraphRelax run ?_
  have len : input.length = n+(reverseGraphRows rows).length+1 := by
    simp only [input,reverseGraphInput_eq,List.length_append,List.length_cons,reverseGraphTallies,List.length_replicate]
    omega
  have same : answer.length = input.length := steinerUnaryReverseGraphAnswer_length (n,rows)
  change _ ≤ 3*input.length+2
  omega

/-- A linear native transition polynomial for both arc orientations. -/
noncomputable def steinerUnaryReverseGraphMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryReverseGraph id steinerUnaryReverseGraphAnswer where
  tm := steinerUnaryReverseGraphMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3*Polynomial.X+Polynomial.C 2
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_C_mul,Polynomial.eval_C,
      Polynomial.eval_X] using steinerUnaryReverseGraphMachine_run request

/-- On finite input rows, the reversed frame is the exact graph input
for the transposed direction, with the same count. -/
theorem steinerUnaryReverseGraphAnswer_fin {n : ℕ} (rows : List (Fin n × Fin n)) :
    steinerUnaryReverseGraphAnswer (n,rows.map steinerUnaryArcValues) =
      encodeSteinerUnaryGraphHopCodes (rows.map Prod.swap) := by
  simp only [steinerUnaryReverseGraphAnswer,encodeSteinerUnaryReverseGraph,encodeSteinerUnaryGraphHopCodes,
    List.map_map,Function.comp_def,steinerUnaryArcValues,Prod.swap_prod_mk,Prod.fst_swap,Prod.snd_swap]

/-- Swapping each list row implements graph reversal even with duplicates. -/
theorem toFinset_map_swap_reverseArcs {n : ℕ} (rows : List (Fin n × Fin n)) :
    (rows.map Prod.swap).toFinset = reverseArcs rows.toFinset := by
  ext arc
  simp [reverseArcs]

end OnlineReachabilityPreservers
