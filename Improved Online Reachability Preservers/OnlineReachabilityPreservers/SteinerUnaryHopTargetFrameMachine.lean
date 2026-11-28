import OnlineReachabilityPreservers.SteinerUnaryHopRoundLoopMachine

/-! Initialize a target column and its round count without reading the matrix. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HopTargetSymbol := SteinerUnaryCappedRowsSymbol
private abbrev HopTargetRegister := Option HopTargetSymbol

private inductive HopTargetPart where
  | cap | before | after
  deriving DecidableEq

private instance : Fintype HopTargetPart where
  elems := {.cap,.before,.after}
  complete part := by cases part <;> decide

private inductive HopTargetLabel where
  | target | vertices | emit (part : HopTargetPart) | restore (part : HopTargetPart)
  | before | after | clear | finish
  deriving Fintype

private abbrev HopTargetProgram := StackMachineTag.Program (Fin 6) HopTargetSymbol HopTargetLabel HopTargetRegister

private def hopTargetTally : HopTargetSymbol := Sum.inr (some true)
private def hopTargetBound : HopTargetSymbol := Sum.inl false
private def hopTargetField : HopTargetSymbol := Sum.inr none
private def hopTargetTallies (n : ℕ) : List HopTargetSymbol := List.replicate n hopTargetTally

private def hopTargetNext (label : HopTargetLabel) : HopTargetProgram := load (fun _ => none) (goto fun _ => label)
private def hopTargetPop (slot : Fin 6) (code : HopTargetProgram) : HopTargetProgram := pop slot (fun _ seen => seen) code
private def hopTargetSeen (r : HopTargetRegister) : HopTargetSymbol := r.getD hopTargetBound

private def hopTargetDelimiter : HopTargetPart → HopTargetSymbol
  | .cap => hopTargetBound
  | _ => hopTargetField

private def hopTargetReturn : HopTargetPart → HopTargetLabel
  | .cap => .before
  | .before => .before
  | .after => .after

private def hopTargetEndPrior : HopTargetProgram := push 4 (fun _ => hopTargetBound) (hopTargetNext .clear)

private def hopTargetProgram : HopTargetLabel → HopTargetProgram
  | .target => hopTargetPop 0 <| branch (· == some hopTargetTally)
      (push 1 (fun _ => hopTargetTally) (hopTargetNext .target)) (hopTargetNext .vertices)
  | .vertices => hopTargetPop 0 <| branch (· == some hopTargetTally)
      (push 2 (fun _ => hopTargetTally) <| push 3 (fun _ => hopTargetTally) <|
        push 4 (fun _ => hopTargetTally) (hopTargetNext .vertices))
      (push 3 (fun _ => hopTargetTally) <| push 4 (fun _ => hopTargetBound) (hopTargetNext (.emit .cap)))
  | .emit part => hopTargetPop 3 <| branch Option.isSome
      (push 5 (fun _ => hopTargetTally) <| push 4 (fun _ => hopTargetTally) (hopTargetNext (.emit part)))
      (push 4 (fun _ => hopTargetDelimiter part) (hopTargetNext (.restore part)))
  | .restore part => hopTargetPop 5 <| branch Option.isSome
      (push 3 (fun _ => hopTargetTally) (hopTargetNext (.restore part))) (hopTargetNext (hopTargetReturn part))
  | .before => hopTargetPop 2 <| branch Option.isSome
      (hopTargetPop 1 <| branch Option.isSome (hopTargetNext (.emit .before))
        (push 4 (fun _ => hopTargetField) (hopTargetNext .after)))
      hopTargetEndPrior
  | .after => hopTargetPop 2 <| branch Option.isSome (hopTargetNext (.emit .after)) hopTargetEndPrior
  | .clear => hopTargetPop 3 <| branch Option.isSome (hopTargetNext .clear) (hopTargetNext .finish)
  | .finish => hopTargetPop 4 <| branch Option.isSome
      (push 0 hopTargetSeen (hopTargetNext .finish)) (load (fun _ => none) halt)

/-- Prepend the unary round count, common sentinel, and initialized
target column to the unchanged transfer-code rows. -/
abbrev steinerUnaryHopTargetFrameMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 0
  Γ _ := HopTargetSymbol
  Λ := HopTargetLabel
  main := .target
  σ := HopTargetRegister
  initialState := none
  m := hopTargetProgram

private def hopTargetTapes (i t r c o w : List HopTargetSymbol) : Fin 6 → List HopTargetSymbol := ![i,t,r,c,o,w]

private def hopTargetCfg (label : Option HopTargetLabel) (i t r c o w : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.Cfg := ⟨label,none,hopTargetTapes i t r c o w⟩

private theorem hopTargetUpdate0 (i t r c o w v : List HopTargetSymbol) :
    Function.update (hopTargetTapes i t r c o w) 0 v = hopTargetTapes v t r c o w := by
  funext s
  fin_cases s <;> simp [hopTargetTapes,Function.update]

private theorem hopTargetUpdate1 (i t r c o w v : List HopTargetSymbol) :
    Function.update (hopTargetTapes i t r c o w) 1 v = hopTargetTapes i v r c o w := by
  funext s
  fin_cases s <;> simp [hopTargetTapes,Function.update]

private theorem hopTargetUpdate2 (i t r c o w v : List HopTargetSymbol) :
    Function.update (hopTargetTapes i t r c o w) 2 v = hopTargetTapes i t v c o w := by
  funext s
  fin_cases s <;> simp [hopTargetTapes,Function.update]

private theorem hopTargetUpdate3 (i t r c o w v : List HopTargetSymbol) :
    Function.update (hopTargetTapes i t r c o w) 3 v = hopTargetTapes i t r v o w := by
  funext s
  fin_cases s <;> simp [hopTargetTapes,Function.update]

private theorem hopTargetUpdate4 (i t r c o w v : List HopTargetSymbol) :
    Function.update (hopTargetTapes i t r c o w) 4 v = hopTargetTapes i t r c v w := by
  funext s
  fin_cases s <;> simp [hopTargetTapes,Function.update]

private theorem hopTargetUpdate5 (i t r c o w v : List HopTargetSymbol) :
    Function.update (hopTargetTapes i t r c o w) 5 v = hopTargetTapes i t r c o v := by
  funext s
  fin_cases s <;> simp [hopTargetTapes,Function.update]

private abbrev HopTargetRun (a b : steinerUnaryHopTargetFrameMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryHopTargetFrameMachine.step a (some b) time

private def hopTargetOne {a b : steinerUnaryHopTargetFrameMachine.Cfg}
    (move : steinerUnaryHopTargetFrameMachine.step a = some b) : HopTargetRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def hopTargetThen {a b c : steinerUnaryHopTargetFrameMachine.Cfg} {x y : ℕ}
    (first : HopTargetRun a b x) (second : HopTargetRun b c y) : HopTargetRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def hopTargetRelax {a b : steinerUnaryHopTargetFrameMachine.Cfg} {x y : ℕ}
    (run : HopTargetRun a b x) (bound : x ≤ y) : HopTargetRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem hopTargetAppend_push (n : ℕ) (tail : List HopTargetSymbol) :
    hopTargetTallies n++hopTargetTally::tail = hopTargetTallies (n+1)++tail := by
  simp only [hopTargetTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem hopTargetTarget_push (i t : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some .target) (hopTargetTally::i) t [] [] [] []) =
      some (hopTargetCfg (some .target) i (hopTargetTally::t) [] [] [] []) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetNext,hopTargetUpdate0,hopTargetUpdate1]
  rfl

private theorem hopTargetTarget_end (i t : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some .target) (hopTargetBound::i) t [] [] [] []) =
      some (hopTargetCfg (some .vertices) i t [] [] [] []) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetNext,hopTargetUpdate0]
  rfl

private def hopTargetReadTarget (n : ℕ) (i t : List HopTargetSymbol) :
    HopTargetRun (hopTargetCfg (some .target) (hopTargetTallies n++hopTargetBound::i) t [] [] [] [])
      (hopTargetCfg (some .vertices) i (hopTargetTallies n++t) [] [] [] []) (n+1) := by
  induction n generalizing t with
  | zero => exact hopTargetOne (hopTargetTarget_end i t)
  | succ n ih =>
    have run := hopTargetThen (hopTargetOne (hopTargetTarget_push _ t)) (ih (hopTargetTally::t))
    rw [hopTargetAppend_push] at run
    exact hopTargetRelax run (by omega)

private theorem hopTargetVertices_push (i t r c o : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some .vertices) (hopTargetTally::i) t r c o []) =
      some (hopTargetCfg (some .vertices) i t (hopTargetTally::r) (hopTargetTally::c) (hopTargetTally::o) []) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetNext,hopTargetUpdate0,hopTargetUpdate2,hopTargetUpdate3,hopTargetUpdate4]
  rfl

private theorem hopTargetVertices_end (i t r c o : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some .vertices) (hopTargetBound::i) t r c o []) =
      some (hopTargetCfg (some (.emit .cap)) i t r (hopTargetTally::c) (hopTargetBound::o) []) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetNext,hopTargetUpdate0,hopTargetUpdate3,hopTargetUpdate4]
  rfl

private def hopTargetReadVertices (n : ℕ) (i t r c o : List HopTargetSymbol) :
    HopTargetRun (hopTargetCfg (some .vertices) (hopTargetTallies n++hopTargetBound::i) t r c o [])
      (hopTargetCfg (some (.emit .cap)) i t (hopTargetTallies n++r) (hopTargetTally::(hopTargetTallies n++c))
        (hopTargetBound::(hopTargetTallies n++o)) []) (n+1) := by
  induction n generalizing r c o with
  | zero => exact hopTargetOne (hopTargetVertices_end i t r c o)
  | succ n ih =>
    have run := hopTargetThen (hopTargetOne (hopTargetVertices_push _ t r c o))
      (ih (hopTargetTally::r) (hopTargetTally::c) (hopTargetTally::o))
    rw [hopTargetAppend_push,hopTargetAppend_push,hopTargetAppend_push] at run
    exact hopTargetRelax run (by omega)

private theorem hopTargetEmit_push (part : HopTargetPart) (i t r c o w : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some (.emit part)) i t r (hopTargetTally::c) o w) =
      some (hopTargetCfg (some (.emit part)) i t r c (hopTargetTally::o) (hopTargetTally::w)) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetNext,hopTargetUpdate3,hopTargetUpdate4,hopTargetUpdate5]
  rfl

private theorem hopTargetEmit_end (part : HopTargetPart) (i t r o w : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some (.emit part)) i t r [] o w) =
      some (hopTargetCfg (some (.restore part)) i t r [] (hopTargetDelimiter part::o) w) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetNext,hopTargetUpdate3,hopTargetUpdate4]
  rfl

private def hopTargetEmit (part : HopTargetPart) (n : ℕ) (i t r o w : List HopTargetSymbol) :
    HopTargetRun (hopTargetCfg (some (.emit part)) i t r (hopTargetTallies n) o w)
      (hopTargetCfg (some (.restore part)) i t r [] (hopTargetDelimiter part::(hopTargetTallies n++o))
        (hopTargetTallies n++w)) (n+1) := by
  induction n generalizing o w with
  | zero => exact hopTargetOne (hopTargetEmit_end part i t r o w)
  | succ n ih =>
    have run := hopTargetThen (hopTargetOne (hopTargetEmit_push part i t r _ o w)) (ih (hopTargetTally::o) (hopTargetTally::w))
    rw [hopTargetAppend_push,hopTargetAppend_push] at run
    exact hopTargetRelax run (by omega)

private theorem hopTargetRestore_push (part : HopTargetPart) (i t r c o w : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some (.restore part)) i t r c o (hopTargetTally::w)) =
      some (hopTargetCfg (some (.restore part)) i t r (hopTargetTally::c) o w) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetNext,hopTargetUpdate3,hopTargetUpdate5]
  rfl

private theorem hopTargetRestore_end (part : HopTargetPart) (i t r c o : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some (.restore part)) i t r c o []) =
      some (hopTargetCfg (some (hopTargetReturn part)) i t r c o []) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetNext,hopTargetUpdate5]
  rfl

private def hopTargetRestore (part : HopTargetPart) (n : ℕ) (i t r c o : List HopTargetSymbol) :
    HopTargetRun (hopTargetCfg (some (.restore part)) i t r c o (hopTargetTallies n))
      (hopTargetCfg (some (hopTargetReturn part)) i t r (hopTargetTallies n++c) o []) (n+1) := by
  induction n generalizing c with
  | zero => exact hopTargetOne (hopTargetRestore_end part i t r c o)
  | succ n ih =>
    have run := hopTargetThen (hopTargetOne (hopTargetRestore_push part i t r c o _)) (ih (hopTargetTally::c))
    rw [hopTargetAppend_push] at run
    exact hopTargetRelax run (by omega)

private def hopTargetCopy (part : HopTargetPart) (n : ℕ) (i t r o : List HopTargetSymbol) :
    HopTargetRun (hopTargetCfg (some (.emit part)) i t r (hopTargetTallies n) o [])
      (hopTargetCfg (some (hopTargetReturn part)) i t r (hopTargetTallies n)
        (hopTargetDelimiter part::(hopTargetTallies n++o)) []) (2*n+2) := by
  have emit := hopTargetEmit part n i t r o []
  rw [List.append_nil] at emit
  have restore := hopTargetRestore part n i t r [] (hopTargetDelimiter part::(hopTargetTallies n++o))
  rw [List.append_nil] at restore
  exact hopTargetRelax (hopTargetThen emit restore) (by omega)

private theorem hopTargetBefore_more (i t r c o : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some .before) i (hopTargetTally::t) (hopTargetTally::r) c o []) =
      some (hopTargetCfg (some (.emit .before)) i t r c o []) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetEndPrior,hopTargetNext,hopTargetUpdate1,hopTargetUpdate2,hopTargetUpdate4]
  rfl

private theorem hopTargetBefore_hit (i r c o : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some .before) i [] (hopTargetTally::r) c o []) =
      some (hopTargetCfg (some .after) i [] r c (hopTargetField::o) []) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetEndPrior,hopTargetNext,hopTargetUpdate1,hopTargetUpdate2,hopTargetUpdate4]
  rfl

private theorem hopTargetAfter_more (i r c o : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some .after) i [] (hopTargetTally::r) c o []) =
      some (hopTargetCfg (some (.emit .after)) i [] r c o []) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetEndPrior,hopTargetNext,hopTargetUpdate2,hopTargetUpdate4]
  rfl

private theorem hopTargetAfter_end (i c o : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some .after) i [] [] c o []) =
      some (hopTargetCfg (some .clear) i [] [] c (hopTargetBound::o) []) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetEndPrior,hopTargetNext,hopTargetUpdate2,hopTargetUpdate4]
  rfl

private def hopTargetFields (cap count : ℕ) : List HopTargetSymbol :=
  encodeSteinerUnaryRoundPriorVector (List.replicate count cap)

private theorem hopTargetField_cons (value : ℕ) (rest : List ℕ) :
    encodeSteinerUnaryRoundPriorVector (value::rest) =
      (hopTargetTallies value++[hopTargetField])++encodeSteinerUnaryRoundPriorVector rest := rfl

private theorem hopTargetFields_reverse (cap count : ℕ) (o : List HopTargetSymbol) :
    (hopTargetFields cap (count+1)).reverse++o =
      (hopTargetFields cap count).reverse++hopTargetField::(hopTargetTallies cap++o) := by
  rw [hopTargetFields,List.replicate_succ,hopTargetField_cons]
  simp only [hopTargetFields,hopTargetTallies,List.reverse_append,List.reverse_replicate,List.reverse_cons,
    List.append_assoc,List.cons_append,List.nil_append]

private def hopTargetBefore (cap t left : ℕ) (i o : List HopTargetSymbol) :
    HopTargetRun (hopTargetCfg (some .before) i (hopTargetTallies t) (hopTargetTallies (left+1+t))
      (hopTargetTallies cap) o [])
      (hopTargetCfg (some .after) i [] (hopTargetTallies left) (hopTargetTallies cap)
        (hopTargetField::((hopTargetFields cap t).reverse++o)) []) ((2*cap+3)*t+1) := by
  induction t generalizing o with
  | zero => exact hopTargetOne (hopTargetBefore_hit i _ _ o)
  | succ t ih =>
    have first := hopTargetOne (hopTargetBefore_more i (hopTargetTallies t) (hopTargetTallies (left+1+t)) (hopTargetTallies cap) o)
    have copy := hopTargetCopy .before cap i (hopTargetTallies t) (hopTargetTallies (left+1+t)) o
    have rest := ih (hopTargetField::(hopTargetTallies cap++o))
    have run := hopTargetThen (hopTargetThen first copy) rest
    rw [hopTargetFields_reverse]
    refine hopTargetRelax run ?_
    simp only [Nat.mul_add,Nat.mul_one]
    omega

private def hopTargetAfter (cap left : ℕ) (i o : List HopTargetSymbol) :
    HopTargetRun (hopTargetCfg (some .after) i [] (hopTargetTallies left) (hopTargetTallies cap) o [])
      (hopTargetCfg (some .after) i [] [] (hopTargetTallies cap) ((hopTargetFields cap left).reverse++o) [])
      ((2*cap+3)*left) := by
  induction left generalizing o with
  | zero => exact ⟨⟨0,rfl⟩,by simp⟩
  | succ left ih =>
    have first := hopTargetOne (hopTargetAfter_more i (hopTargetTallies left) (hopTargetTallies cap) o)
    have copy := hopTargetCopy .after cap i [] (hopTargetTallies left) o
    have rest := ih (hopTargetField::(hopTargetTallies cap++o))
    have run := hopTargetThen (hopTargetThen first copy) rest
    rw [hopTargetFields_reverse]
    refine hopTargetRelax run ?_
    simp only [Nat.mul_add,Nat.mul_one]
    omega

private theorem hopTargetClear_push (i c o : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some .clear) i [] [] (hopTargetTally::c) o []) =
      some (hopTargetCfg (some .clear) i [] [] c o []) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetNext,hopTargetUpdate3]
  rfl

private theorem hopTargetClear_end (i o : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some .clear) i [] [] [] o []) =
      some (hopTargetCfg (some .finish) i [] [] [] o []) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetNext,hopTargetUpdate3]
  rfl

private def hopTargetClear (n : ℕ) (i o : List HopTargetSymbol) :
    HopTargetRun (hopTargetCfg (some .clear) i [] [] (hopTargetTallies n) o [])
      (hopTargetCfg (some .finish) i [] [] [] o []) (n+1) := by
  induction n with
  | zero => exact hopTargetOne (hopTargetClear_end i o)
  | succ n ih =>
    exact hopTargetRelax (hopTargetThen (hopTargetOne (hopTargetClear_push i _ o)) ih) (by omega)

private theorem hopTargetFinish_push (symbol : HopTargetSymbol) (i o : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some .finish) i [] [] [] (symbol::o) []) =
      some (hopTargetCfg (some .finish) (symbol::i) [] [] [] o []) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetNext,hopTargetSeen,hopTargetUpdate0,hopTargetUpdate4]
  rfl

private theorem hopTargetFinish_end (i : List HopTargetSymbol) :
    steinerUnaryHopTargetFrameMachine.step (hopTargetCfg (some .finish) i [] [] [] [] []) =
      some (hopTargetCfg none i [] [] [] [] []) := by
  simp only [FinTM2.step,steinerUnaryHopTargetFrameMachine,hopTargetCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTargetProgram,hopTargetPop,hopTargetUpdate4]
  rfl

private def hopTargetFinish (i o : List HopTargetSymbol) :
    HopTargetRun (hopTargetCfg (some .finish) i [] [] [] o []) (hopTargetCfg none (o.reverse++i) [] [] [] [] [])
      (o.length+1) := by
  induction o generalizing i with
  | nil => exact hopTargetOne (hopTargetFinish_end i)
  | cons symbol o ih =>
    have run := hopTargetThen (hopTargetOne (hopTargetFinish_push symbol i o)) (ih (symbol::i))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

/-- The chosen target precedes the vertex count and the unchanged code rows. -/
def encodeSteinerUnaryHopTargetFrame {n : ℕ} (target : Fin n) (matrix : List SteinerUnaryCappedRowsSymbol) :
    List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryRoundCap target.val++encodeSteinerUnaryRoundCap n++matrix

/-- The initialized prior column has zero at the target and the
unreachable sentinel everywhere else. -/
def steinerUnaryHopTargetInitialValues {n : ℕ} (target : Fin n) : List ℕ :=
  List.replicate target.val (n+1)++0::List.replicate (n-target.val-1) (n+1)

private def hopTargetPrefix {n : ℕ} (target : Fin n) : List HopTargetSymbol :=
  encodeSteinerUnaryRoundCap n++encodeSteinerUnaryRoundCap (n+1)++
    encodeSteinerUnaryRoundPriorVector (steinerUnaryHopTargetInitialValues target)++[hopTargetBound]

/-- The emitted prefix is the exact round count, cap and initial prior. -/
def steinerUnaryHopTargetFrameAnswer {n : ℕ} (target : Fin n) (matrix : List SteinerUnaryCappedRowsSymbol) :
    List SteinerUnaryCappedRowsSymbol :=
  hopTargetPrefix target++matrix

private theorem hopTargetInit (word : List HopTargetSymbol) :
    initList steinerUnaryHopTargetFrameMachine word = hopTargetCfg (some .target) word [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 6 → List HopTargetSymbol =>
    (⟨some .target,none,tapes⟩ : steinerUnaryHopTargetFrameMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem hopTargetHalt (word : List HopTargetSymbol) :
    haltList steinerUnaryHopTargetFrameMachine word = hopTargetCfg none word [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 6 → List HopTargetSymbol =>
    (⟨none,none,tapes⟩ : steinerUnaryHopTargetFrameMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem hopTargetCap_word (n : ℕ) (tail : List HopTargetSymbol) :
    encodeSteinerUnaryRoundCap n++tail = hopTargetTallies n++hopTargetBound::tail := by
  simp only [encodeSteinerUnaryRoundCap,hopTargetTallies,hopTargetTally,hopTargetBound,List.append_assoc,List.singleton_append]

private theorem hopTargetCap_reverse (n : ℕ) :
    (encodeSteinerUnaryRoundCap n).reverse = hopTargetBound::hopTargetTallies n := by
  simp [encodeSteinerUnaryRoundCap,hopTargetBound,hopTargetTallies,hopTargetTally]

private theorem hopTargetFrameAppend (a b : List ℕ) :
    encodeSteinerUnaryRoundPriorVector (a++b) =
      encodeSteinerUnaryRoundPriorVector a++encodeSteinerUnaryRoundPriorVector b := by
  simp only [encodeSteinerUnaryRoundPriorVector,List.flatMap_append]

private theorem hopTargetPrefix_size {n : ℕ} (target : Fin n) :
    (hopTargetPrefix target).length ≤ n^2+4*n+4 := by
  have fit := target.isLt
  have sum := encodeSteinerUnaryRoundPriorVector_length (steinerUnaryHopTargetInitialValues target)
  simp only [steinerUnaryHopTargetInitialValues,List.sum_append,List.sum_cons,List.sum_replicate,Nat.nsmul_eq_mul,
    List.length_append,List.length_replicate,List.length_cons,Nat.zero_add] at sum
  have count : target.val+(n-target.val-1)+1 = n := by omega
  have mass : target.val*(n+1)+(n-target.val-1)*(n+1) = n^2-1 := by
    have h : target.val+(n-target.val-1) = n-1 := by omega
    rw [← Nat.add_mul,h,Nat.sub_mul,pow_two]
    simp only [Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  have priorLength : (encodeSteinerUnaryRoundPriorVector (steinerUnaryHopTargetInitialValues target)).length ≤ n^2+2*n := by
    rw [steinerUnaryHopTargetInitialValues,sum]
    omega
  simp only [hopTargetPrefix,encodeSteinerUnaryRoundCap,List.length_append,List.length_replicate,List.length_singleton]
  omega

/-- Build the exact initialized frame in quadratic native time while
leaving the supplied matrix suffix on the live input tape. -/
def steinerUnaryHopTargetFrameMachine_run {n : ℕ} (target : Fin n) (matrix : List SteinerUnaryCappedRowsSymbol) :
    let input := encodeSteinerUnaryHopTargetFrame target matrix
    TM2OutputsInTime steinerUnaryHopTargetFrameMachine input (some (steinerUnaryHopTargetFrameAnswer target matrix))
      (5*input.length^2+20*input.length+20) := by
  let X := (encodeSteinerUnaryHopTargetFrame target matrix).length
  let left := n-target.val-1
  let count := encodeSteinerUnaryRoundCap n
  let cap := encodeSteinerUnaryRoundCap (n+1)
  let prior := encodeSteinerUnaryRoundPriorVector (steinerUnaryHopTargetInitialValues target)
  let headWord := hopTargetPrefix target
  have valid := target.isLt
  have nEq : left+1+target.val = n := by dsimp [left]; omega
  have readTarget := hopTargetReadTarget target.val (encodeSteinerUnaryRoundCap n++matrix) []
  rw [List.append_nil,← hopTargetCap_word] at readTarget
  have vertices := hopTargetReadVertices n matrix (hopTargetTallies target.val) [] [] []
  rw [← hopTargetCap_word] at vertices
  simp only [List.append_nil] at vertices
  have more : hopTargetTally::hopTargetTallies n = hopTargetTallies (n+1) := rfl
  rw [more,← hopTargetCap_reverse] at vertices
  have copy := hopTargetCopy .cap (n+1) matrix (hopTargetTallies target.val) (hopTargetTallies n) count.reverse
  simp only [hopTargetReturn,hopTargetDelimiter] at copy
  have capWord : cap.reverse++count.reverse = hopTargetBound::(hopTargetTallies (n+1)++count.reverse) := by
    dsimp only [cap]
    rw [hopTargetCap_reverse,List.cons_append]
  rw [← capWord] at copy
  have before := hopTargetBefore (n+1) target.val left matrix (cap.reverse++count.reverse)
  rw [nEq] at before
  have after := hopTargetAfter (n+1) left matrix
    (hopTargetField::((hopTargetFields (n+1) target.val).reverse++(cap.reverse++count.reverse)))
  have stages := hopTargetThen (hopTargetThen (hopTargetThen (hopTargetThen readTarget vertices) copy) before) after
  have shaped :
      (hopTargetFields (n+1) left).reverse++
        hopTargetField::((hopTargetFields (n+1) target.val).reverse++(cap.reverse++count.reverse)) =
      prior.reverse++(cap.reverse++count.reverse) := by
    dsimp only [prior,steinerUnaryHopTargetInitialValues,left]
    rw [hopTargetFrameAppend,hopTargetField_cons]
    simp only [hopTargetTallies,hopTargetFields,List.replicate_zero,List.nil_append,List.reverse_append,List.reverse_cons,
      List.append_assoc,List.cons_append]
  rw [shaped] at stages
  have close := hopTargetOne (hopTargetAfter_end matrix (hopTargetTallies (n+1)) (prior.reverse++(cap.reverse++count.reverse)))
  have word : hopTargetBound::(prior.reverse++(cap.reverse++count.reverse)) = headWord.reverse := by
    simp only [headWord,hopTargetPrefix,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.append_assoc,count,cap,prior]
  have startFinish := hopTargetThen stages close
  rw [word] at startFinish
  have clear := hopTargetClear (n+1) matrix headWord.reverse
  have finish := hopTargetFinish matrix headWord.reverse
  rw [List.reverse_reverse,List.length_reverse] at finish
  have run := hopTargetThen (hopTargetThen startFinish clear) finish
  have inputShape : encodeSteinerUnaryHopTargetFrame target matrix =
      encodeSteinerUnaryRoundCap target.val++(encodeSteinerUnaryRoundCap n++matrix) := by
    rw [encodeSteinerUnaryHopTargetFrame,List.append_assoc]
  rw [← inputShape] at run
  change HopTargetRun (initList steinerUnaryHopTargetFrameMachine (encodeSteinerUnaryHopTargetFrame target matrix))
    (haltList steinerUnaryHopTargetFrameMachine (steinerUnaryHopTargetFrameAnswer target matrix)) _
  rw [hopTargetInit,hopTargetHalt]
  refine hopTargetRelax run ?_
  have size : headWord.length ≤ n^2+4*n+4 := hopTargetPrefix_size target
  have le : n ≤ X := by
    simp only [X,encodeSteinerUnaryHopTargetFrame,encodeSteinerUnaryRoundCap,List.length_append,List.length_replicate,
      List.length_singleton]
    omega
  have sq := Nat.pow_le_pow_left le 2
  have jobs : (2*(n+1)+3)*target.val+(2*(n+1)+3)*left ≤ 2*n^2+5*n := by
    rw [← Nat.mul_add]
    calc
      _ ≤ (2*(n+1)+3)*n := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  change _ ≤ 5*X^2+20*X+20
  omega

/-- Building the prefix requires at most quadratic space in the input length. -/
theorem steinerUnaryHopTargetFrameAnswer_length_le {n : ℕ} (target : Fin n) (matrix : List SteinerUnaryCappedRowsSymbol) :
    let X := (encodeSteinerUnaryHopTargetFrame target matrix).length
    (steinerUnaryHopTargetFrameAnswer target matrix).length ≤ X^2+5*X+4 := by
  let X := (encodeSteinerUnaryHopTargetFrame target matrix).length
  have inputSize : X = target.val+1+(n+1)+matrix.length := by
    simp only [X,encodeSteinerUnaryHopTargetFrame,encodeSteinerUnaryRoundCap,List.length_append,List.length_replicate,
      List.length_singleton]
  have fit : n ≤ X := by omega
  have sq := Nat.pow_le_pow_left fit 2
  have prefixSize := hopTargetPrefix_size target
  change (hopTargetPrefix target++matrix).length ≤ X^2+5*X+4
  rw [List.length_append]
  omega

/-- The actual prefix builder has a quadratic transition polynomial. -/
noncomputable def steinerUnaryHopTargetFrameMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, Fin n × List SteinerUnaryCappedRowsSymbol => encodeSteinerUnaryHopTargetFrame request.2.1 request.2.2)
      id (fun request => steinerUnaryHopTargetFrameAnswer request.2.1 request.2.2) where
  tm := steinerUnaryHopTargetFrameMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 5*Polynomial.X^2+Polynomial.C 20*Polynomial.X+Polynomial.C 20
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_C_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_pow] using steinerUnaryHopTargetFrameMachine_run request.2.1 request.2.2

/-- The initialized prior equals the graph recurrence at depth zero. -/
theorem steinerUnaryHopTargetInitialValues_eq {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) :
    steinerUnaryHopTargetInitialValues target =
      List.ofFn fun source => steinerDistanceHopRounds G 0 (source,target) := by
  have valid := target.isLt
  apply List.ext_getElem
  · simp only [steinerUnaryHopTargetInitialValues,List.length_append,List.length_replicate,List.length_cons,List.length_ofFn]
    omega
  · intro i left right
    have bounded : i < n := by simpa only [List.length_ofFn] using right
    simp only [List.getElem_ofFn,steinerDistanceHopRounds,Fintype.card_fin]
    by_cases before : i < target.val
    · have neq : (⟨i,bounded⟩ : Fin n) ≠ target := fun eq => (Nat.ne_of_lt before) (congrArg Fin.val eq)
      rw [ite_eq_right neq]
      have index : i < (List.replicate target.val (n+1)).length := by simpa only [List.length_replicate] using before
      simp only [steinerUnaryHopTargetInitialValues,List.getElem_append_left index,List.getElem_replicate]
    · have index : (List.replicate target.val (n+1)).length ≤ i := by simpa using (Nat.le_of_not_gt before)
      simp only [steinerUnaryHopTargetInitialValues,List.getElem_append_right index,List.length_replicate]
      by_cases same : i = target.val
      · simp [same]
      · have neq : (⟨i,bounded⟩ : Fin n) ≠ target := fun eq => same (congrArg Fin.val eq)
        obtain ⟨j,shift⟩ : ∃ j, i-target.val = j+1 := by
          exact ⟨i-target.val-1,by omega⟩
        simp [shift,neq,List.getElem_replicate]

/-- The generated prefix and unchanged transfer rows are exactly the
input to the native repeated hop machine at depth zero. -/
theorem steinerUnaryHopTargetFrameAnswer_hops {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) :
    steinerUnaryHopTargetFrameAnswer target (encodeSteinerUnaryRoundDistances
      (List.ofFn fun source => List.ofFn fun next => steinerHopTransferCode G (source,next))) =
      encodeSteinerUnaryHopRoundLoop G target 0 n := by
  rw [steinerUnaryHopTargetFrameAnswer,hopTargetPrefix,steinerUnaryHopTargetInitialValues_eq G]
  rw [encodeSteinerUnaryHopRoundLoop,encodeSteinerUnaryDistanceRound_components]
  simp only [encodeSteinerUnaryRoundCap,steinerHopTransferRoundRequest,Vector.toList_ofFn,List.map_ofFn,
    Function.comp_def,hopTargetBound,List.append_assoc,List.cons_append,List.nil_append]
  rfl

end OnlineReachabilityPreservers
