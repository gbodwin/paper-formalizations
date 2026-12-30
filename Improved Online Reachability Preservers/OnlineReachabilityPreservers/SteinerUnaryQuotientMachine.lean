import OnlineReachabilityPreservers.SteinerStackTagging
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Compute the natural quotient used in the unary seed-budget arithmetic. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev QuotientSymbol := Option Bool
private abbrev QuotientRegister := Option QuotientSymbol

private inductive QuotientClear where
  | input | divisor | matched
  deriving DecidableEq

private instance : Fintype QuotientClear where
  elems := {.input,.divisor,.matched}
  complete phase := by cases phase <;> decide

private inductive QuotientLabel where
  | read | start | divide | restore | clear (phase : QuotientClear) | finish
  deriving Fintype

private abbrev QuotientProgram := StackMachineTag.Program (Fin 4) QuotientSymbol QuotientLabel QuotientRegister

private def quotientTally : QuotientSymbol := some true
private def quotientTallies (n : ℕ) : List QuotientSymbol := List.replicate n quotientTally
private def quotientNext (label : QuotientLabel) : QuotientProgram := load (fun _ => none) (goto fun _ => label)
private def quotientPop (slot : Fin 4) (code : QuotientProgram) : QuotientProgram := pop slot (fun _ seen => seen) code
private def quotientPeek (slot : Fin 4) (code : QuotientProgram) : QuotientProgram := peek slot (fun _ seen => seen) code

private def quotientClearSlot : QuotientClear → Fin 4
  | .input => 0
  | .divisor => 1
  | .matched => 2

private def quotientClearReturn : QuotientClear → QuotientLabel
  | .input => .clear .divisor
  | .divisor => .clear .matched
  | .matched => .finish

private def quotientProgram : QuotientLabel → QuotientProgram
  | .read => quotientPop 0 <| branch (· == some quotientTally)
      (push 1 (fun _ => quotientTally) (quotientNext .read)) (quotientNext .start)
  | .start => quotientPeek 1 <| branch Option.isSome (quotientNext .divide) (quotientNext (.clear .input))
  | .divide => quotientPop 1 <| branch Option.isSome
      (quotientPop 0 <| branch Option.isSome
        (push 2 (fun _ => quotientTally) (quotientNext .divide)) (quotientNext (.clear .input)))
      (push 3 (fun _ => quotientTally) (quotientNext .restore))
  | .restore => quotientPop 2 <| branch Option.isSome
      (push 1 (fun _ => quotientTally) (quotientNext .restore)) (quotientNext .divide)
  | .clear phase => quotientPop (quotientClearSlot phase) <| branch Option.isSome
      (quotientNext (.clear phase)) (quotientNext (quotientClearReturn phase))
  | .finish => quotientPop 3 <| branch Option.isSome
      (push 0 (fun _ => quotientTally) (quotientNext .finish)) (load (fun _ => none) halt)

/-- Match one full divisor against the numerator for each quotient
tally. Ignore the final partial group and use the natural-number convention at a zero divisor. -/
abbrev steinerUnaryQuotientMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 0
  Γ _ := QuotientSymbol
  Λ := QuotientLabel
  main := .read
  σ := QuotientRegister
  initialState := none
  m := quotientProgram

private def quotientTapes (i d w q : List QuotientSymbol) : Fin 4 → List QuotientSymbol := ![i,d,w,q]

private def quotientCfg (label : Option QuotientLabel) (i d w q : List QuotientSymbol) : steinerUnaryQuotientMachine.Cfg :=
  ⟨label,none,quotientTapes i d w q⟩

private theorem quotientUpdate0 (i d w q value : List QuotientSymbol) :
    Function.update (quotientTapes i d w q) 0 value = quotientTapes value d w q := by
  funext i
  fin_cases i <;> simp [quotientTapes,Function.update]

private theorem quotientUpdate1 (i d w q value : List QuotientSymbol) :
    Function.update (quotientTapes i d w q) 1 value = quotientTapes i value w q := by
  funext i
  fin_cases i <;> simp [quotientTapes,Function.update]

private theorem quotientUpdate2 (i d w q value : List QuotientSymbol) :
    Function.update (quotientTapes i d w q) 2 value = quotientTapes i d value q := by
  funext i
  fin_cases i <;> simp [quotientTapes,Function.update]

private theorem quotientUpdate3 (i d w q value : List QuotientSymbol) :
    Function.update (quotientTapes i d w q) 3 value = quotientTapes i d w value := by
  funext i
  fin_cases i <;> simp [quotientTapes,Function.update]

private abbrev QuotientRun (a b : steinerUnaryQuotientMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryQuotientMachine.step a (some b) time

private def quotientOne {a b : steinerUnaryQuotientMachine.Cfg}
    (step : steinerUnaryQuotientMachine.step a = some b) : QuotientRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def quotientThen {a b c : steinerUnaryQuotientMachine.Cfg} {x y : ℕ}
    (first : QuotientRun a b x) (second : QuotientRun b c y) : QuotientRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def quotientRelax {a b : steinerUnaryQuotientMachine.Cfg} {x y : ℕ}
    (run : QuotientRun a b x) (bound : x ≤ y) : QuotientRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem quotientAppend_push (n : ℕ) (word : List QuotientSymbol) :
    quotientTallies n++quotientTally::word = quotientTallies (n+1)++word := by
  simp only [quotientTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem quotientRead_push (i d : List QuotientSymbol) :
    steinerUnaryQuotientMachine.step (quotientCfg (some .read) (quotientTally::i) d [] []) =
      some (quotientCfg (some .read) i (quotientTally::d) [] []) := by
  simp only [FinTM2.step,steinerUnaryQuotientMachine,quotientCfg,TM2.step,TM2.stepAux,
    quotientProgram,quotientPop,quotientNext,quotientUpdate0,quotientUpdate1]
  rfl

private theorem quotientRead_end (i d : List QuotientSymbol) :
    steinerUnaryQuotientMachine.step (quotientCfg (some .read) (none::i) d [] []) =
      some (quotientCfg (some .start) i d [] []) := by
  simp only [FinTM2.step,steinerUnaryQuotientMachine,quotientCfg,TM2.step,TM2.stepAux,
    quotientProgram,quotientPop,quotientNext,quotientUpdate0]
  rfl

private def quotientRead (n : ℕ) (i d : List QuotientSymbol) :
    QuotientRun (quotientCfg (some .read) (quotientTallies n++none::i) d [] [])
      (quotientCfg (some .start) i (quotientTallies n++d) [] []) (n+1) := by
  induction n generalizing d with
  | zero => exact quotientOne (quotientRead_end i d)
  | succ n ih =>
    have run := quotientThen (quotientOne (quotientRead_push _ d)) (ih (quotientTally::d))
    rw [quotientAppend_push] at run
    exact quotientRelax run (by omega)

private theorem quotientStart_positive (i d : List QuotientSymbol) :
    steinerUnaryQuotientMachine.step (quotientCfg (some .start) i (quotientTally::d) [] []) =
      some (quotientCfg (some .divide) i (quotientTally::d) [] []) := by
  simp only [FinTM2.step,steinerUnaryQuotientMachine,quotientCfg,TM2.step,TM2.stepAux,
    quotientProgram,quotientPeek,quotientNext]
  rfl

private theorem quotientStart_zero (i : List QuotientSymbol) :
    steinerUnaryQuotientMachine.step (quotientCfg (some .start) i [] [] []) =
      some (quotientCfg (some (.clear .input)) i [] [] []) := by
  simp only [FinTM2.step,steinerUnaryQuotientMachine,quotientCfg,TM2.step,TM2.stepAux,
    quotientProgram,quotientPeek,quotientNext]
  rfl

private theorem quotientMatch_push (i d w q : List QuotientSymbol) :
    steinerUnaryQuotientMachine.step (quotientCfg (some .divide) (quotientTally::i) (quotientTally::d) w q) =
      some (quotientCfg (some .divide) i d (quotientTally::w) q) := by
  simp only [FinTM2.step,steinerUnaryQuotientMachine,quotientCfg,TM2.step,TM2.stepAux,
    quotientProgram,quotientPop,quotientNext,quotientUpdate0,quotientUpdate1,quotientUpdate2,quotientUpdate3]
  rfl

private theorem quotientMatch_short (d w q : List QuotientSymbol) :
    steinerUnaryQuotientMachine.step (quotientCfg (some .divide) [] (quotientTally::d) w q) =
      some (quotientCfg (some (.clear .input)) [] d w q) := by
  simp only [FinTM2.step,steinerUnaryQuotientMachine,quotientCfg,TM2.step,TM2.stepAux,
    quotientProgram,quotientPop,quotientNext,quotientUpdate0,quotientUpdate1,quotientUpdate2,quotientUpdate3]
  rfl

private theorem quotientMatch_end (i w q : List QuotientSymbol) :
    steinerUnaryQuotientMachine.step (quotientCfg (some .divide) i [] w q) =
      some (quotientCfg (some .restore) i [] w (quotientTally::q)) := by
  simp only [FinTM2.step,steinerUnaryQuotientMachine,quotientCfg,TM2.step,TM2.stepAux,
    quotientProgram,quotientPop,quotientNext,quotientUpdate0,quotientUpdate1,quotientUpdate2,quotientUpdate3]
  rfl

private def quotientMatch (n : ℕ) (i d w q : List QuotientSymbol) :
    QuotientRun (quotientCfg (some .divide) (quotientTallies n++i) (quotientTallies n++d) w q)
      (quotientCfg (some .divide) i d (quotientTallies n++w) q) n := by
  induction n generalizing w with
  | zero => exact ⟨⟨0,rfl⟩,le_rfl⟩
  | succ n ih =>
    have run := quotientThen (quotientOne (quotientMatch_push _ _ w q)) (ih (quotientTally::w))
    rw [quotientAppend_push] at run
    exact quotientRelax run (by omega)

private theorem quotientRestore_push (i d w q : List QuotientSymbol) :
    steinerUnaryQuotientMachine.step (quotientCfg (some .restore) i d (quotientTally::w) q) =
      some (quotientCfg (some .restore) i (quotientTally::d) w q) := by
  simp only [FinTM2.step,steinerUnaryQuotientMachine,quotientCfg,TM2.step,TM2.stepAux,
    quotientProgram,quotientPop,quotientNext,quotientUpdate1,quotientUpdate2]
  rfl

private theorem quotientRestore_end (i d q : List QuotientSymbol) :
    steinerUnaryQuotientMachine.step (quotientCfg (some .restore) i d [] q) =
      some (quotientCfg (some .divide) i d [] q) := by
  simp only [FinTM2.step,steinerUnaryQuotientMachine,quotientCfg,TM2.step,TM2.stepAux,
    quotientProgram,quotientPop,quotientNext,quotientUpdate2]
  rfl

private def quotientRestore (n : ℕ) (i d q : List QuotientSymbol) :
    QuotientRun (quotientCfg (some .restore) i d (quotientTallies n) q)
      (quotientCfg (some .divide) i (quotientTallies n++d) [] q) (n+1) := by
  induction n generalizing d with
  | zero => exact quotientOne (quotientRestore_end i d q)
  | succ n ih =>
    have run := quotientThen (quotientOne (quotientRestore_push i d _ q)) (ih (quotientTally::d))
    rw [quotientAppend_push] at run
    exact quotientRelax run (by omega)

private def quotientGroup (d : ℕ) (i q : List QuotientSymbol) :
    QuotientRun (quotientCfg (some .divide) (quotientTallies d++i) (quotientTallies d) [] q)
      (quotientCfg (some .divide) i (quotientTallies d) [] (quotientTally::q)) (2*d+2) := by
  have consume := quotientMatch d i [] [] q
  rw [List.append_nil] at consume
  have credit := quotientOne (quotientMatch_end i (quotientTallies d) q)
  have restore := quotientRestore d i [] (quotientTally::q)
  rw [List.append_nil] at restore
  exact quotientRelax (quotientThen (quotientThen consume credit) restore) (by omega)

private def quotientGroups (count d r : ℕ) (q : List QuotientSymbol) :
    QuotientRun (quotientCfg (some .divide) (quotientTallies (d*count+r)) (quotientTallies d) [] q)
      (quotientCfg (some .divide) (quotientTallies r) (quotientTallies d) [] (quotientTallies count++q)) ((2*d+2)*count) := by
  induction count generalizing q with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,quotientTallies,List.replicate_zero,List.nil_append] using
      (show QuotientRun (quotientCfg (some .divide) (quotientTallies r) (quotientTallies d) [] q)
        (quotientCfg (some .divide) (quotientTallies r) (quotientTallies d) [] q) 0 from ⟨⟨0,rfl⟩,le_rfl⟩)
  | succ count ih =>
    have run := quotientThen (quotientGroup d (quotientTallies (d*count+r)) q) (ih (quotientTally::q))
    rw [quotientAppend_push] at run
    have split : quotientTallies (d*(count+1)+r) = quotientTallies d++quotientTallies (d*count+r) := by
      rw [show d*(count+1)+r = d+(d*count+r) by simp only [Nat.mul_add,Nat.mul_one]; omega]
      simp only [quotientTallies,List.replicate_add]
    rw [split]
    refine quotientRelax run ?_
    simp only [Nat.mul_add,Nat.mul_one]
    omega

private def quotientClearCfg (phase : QuotientClear) (label : QuotientLabel) (word a b q : List QuotientSymbol) :
    steinerUnaryQuotientMachine.Cfg :=
  match phase with
  | .input => quotientCfg (some label) word a b q
  | .divisor => quotientCfg (some label) a word b q
  | .matched => quotientCfg (some label) a b word q

private theorem quotientClear_push (phase : QuotientClear) (symbol : QuotientSymbol) (word a b q : List QuotientSymbol) :
    steinerUnaryQuotientMachine.step (quotientClearCfg phase (.clear phase) (symbol::word) a b q) =
      some (quotientClearCfg phase (.clear phase) word a b q) := by
  cases phase <;> simp only [FinTM2.step,steinerUnaryQuotientMachine,quotientClearCfg,quotientCfg,TM2.step,TM2.stepAux,
    quotientProgram,quotientPop,quotientNext,quotientClearSlot,quotientClearReturn,quotientUpdate0,quotientUpdate1,
    quotientUpdate2] <;> rfl

private theorem quotientClear_end (phase : QuotientClear) (a b q : List QuotientSymbol) :
    steinerUnaryQuotientMachine.step (quotientClearCfg phase (.clear phase) [] a b q) =
      some (quotientClearCfg phase (quotientClearReturn phase) [] a b q) := by
  cases phase <;> simp only [FinTM2.step,steinerUnaryQuotientMachine,quotientClearCfg,quotientCfg,TM2.step,TM2.stepAux,
    quotientProgram,quotientPop,quotientNext,quotientClearSlot,quotientClearReturn,quotientUpdate0,quotientUpdate1,
    quotientUpdate2] <;> rfl

private def quotientClearRun (phase : QuotientClear) (word a b q : List QuotientSymbol) :
    QuotientRun (quotientClearCfg phase (.clear phase) word a b q)
      (quotientClearCfg phase (quotientClearReturn phase) [] a b q) (word.length+1) := by
  induction word with
  | nil => exact quotientOne (quotientClear_end phase a b q)
  | cons symbol word ih =>
    refine quotientRelax (quotientThen (quotientOne (quotientClear_push phase symbol word a b q)) ih) ?_
    simp only [List.length_cons]
    omega

private theorem quotientFinish_push (i q : List QuotientSymbol) :
    steinerUnaryQuotientMachine.step (quotientCfg (some .finish) i [] [] (quotientTally::q)) =
      some (quotientCfg (some .finish) (quotientTally::i) [] [] q) := by
  simp only [FinTM2.step,steinerUnaryQuotientMachine,quotientCfg,TM2.step,TM2.stepAux,
    quotientProgram,quotientPop,quotientNext,quotientUpdate0,quotientUpdate3]
  rfl

private theorem quotientFinish_end (i : List QuotientSymbol) :
    steinerUnaryQuotientMachine.step (quotientCfg (some .finish) i [] [] []) = some (quotientCfg none i [] [] []) := by
  simp only [FinTM2.step,steinerUnaryQuotientMachine,quotientCfg,TM2.step,TM2.stepAux,
    quotientProgram,quotientPop,quotientUpdate3]
  rfl

private def quotientFinish (n : ℕ) (i : List QuotientSymbol) :
    QuotientRun (quotientCfg (some .finish) i [] [] (quotientTallies n)) (quotientCfg none (quotientTallies n++i) [] [] [])
      (n+1) := by
  induction n generalizing i with
  | zero => exact quotientOne (quotientFinish_end i)
  | succ n ih =>
    have run := quotientThen (quotientOne (quotientFinish_push i _)) (ih (quotientTally::i))
    rw [quotientAppend_push] at run
    exact quotientRelax run (by omega)

private def quotientCleanup (i d w : List QuotientSymbol) (n : ℕ) :
    QuotientRun (quotientCfg (some (.clear .input)) i d w (quotientTallies n))
      (quotientCfg none (quotientTallies n) [] [] []) (i.length+d.length+w.length+n+4) := by
  let q := quotientTallies n
  have clearInput := quotientClearRun .input i d w q
  have clearDivisor := quotientClearRun .divisor d [] w q
  have clearMatched := quotientClearRun .matched w [] [] q
  simp only [quotientClearCfg,quotientClearReturn] at clearInput clearDivisor clearMatched
  have finish := quotientFinish n []
  rw [List.append_nil] at finish
  refine quotientRelax (quotientThen (quotientThen (quotientThen clearInput clearDivisor) clearMatched) finish) ?_
  omega

private def quotientShort (r left q : ℕ) :
    QuotientRun (quotientCfg (some .divide) (quotientTallies r) (quotientTallies (r+(left+1))) [] (quotientTallies q))
      (quotientCfg none (quotientTallies q) [] [] []) (2*r+left+q+5) := by
  have matchPrefix := quotientMatch r [] (quotientTally::quotientTallies left) [] (quotientTallies q)
  simp only [List.append_nil] at matchPrefix
  have stop := quotientOne (quotientMatch_short (quotientTallies left) (quotientTallies r) (quotientTallies q))
  have run := quotientThen (quotientThen matchPrefix stop)
    (quotientCleanup [] (quotientTallies left) (quotientTallies r) q)
  have frame : quotientTallies (r+(left+1)) = quotientTallies r++quotientTally::quotientTallies left := by
    simp only [quotientTallies,List.replicate_add,List.replicate_succ]
  rw [frame]
  refine quotientRelax run ?_
  simp only [quotientTallies,List.length_nil,List.length_replicate]
  omega

/-- The unary divisor comes first, separated from the unary numerator. -/
def encodeSteinerUnaryQuotient (request : ℕ × ℕ) : List (Option Bool) :=
  quotientTallies request.2++none::quotientTallies request.1

/-- The natural quotient in unary. -/
def steinerUnaryQuotientAnswer (request : ℕ × ℕ) : List (Option Bool) :=
  quotientTallies (request.1/request.2)

private theorem quotient_init (word : List QuotientSymbol) :
    initList steinerUnaryQuotientMachine word = quotientCfg (some .read) word [] [] [] := by
  apply congrArg (fun tapes : Fin 4 → List QuotientSymbol =>
    (⟨some .read,none,tapes⟩ : steinerUnaryQuotientMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem quotient_halt (word : List QuotientSymbol) :
    haltList steinerUnaryQuotientMachine word = quotientCfg none word [] [] [] := by
  apply congrArg (fun tapes : Fin 4 → List QuotientSymbol =>
    (⟨none,none,tapes⟩ : steinerUnaryQuotientMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- Actual transitions are linear in the unary operands. -/
def steinerUnaryQuotientMachine_run (request : ℕ × ℕ) :
    let word := encodeSteinerUnaryQuotient request
    TM2OutputsInTime steinerUnaryQuotientMachine word (some (steinerUnaryQuotientAnswer request)) (6*word.length+8) := by
  rcases request with ⟨n,d⟩
  let input := encodeSteinerUnaryQuotient (n,d)
  have inputLen : input.length = d+n+1 := by
    simp only [input,encodeSteinerUnaryQuotient,quotientTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  have read := quotientRead d (quotientTallies n) []
  rw [List.append_nil] at read
  change QuotientRun (initList steinerUnaryQuotientMachine input) (haltList steinerUnaryQuotientMachine _) _
  rw [quotient_init,quotient_halt,inputLen]
  by_cases zero : d = 0
  · subst d
    have start := quotientOne (quotientStart_zero (quotientTallies n))
    have rest := quotientCleanup (quotientTallies n) [] [] 0
    have run := quotientThen (quotientThen read start) rest
    have answer : steinerUnaryQuotientAnswer (n,0) = [] := by simp [steinerUnaryQuotientAnswer,quotientTallies]
    rw [answer]
    refine quotientRelax run ?_
    simp only [quotientTallies,List.length_replicate,List.length_nil]
    omega
  · let q := n/d
    let r := n%d
    let left := d-r-1
    have positive : 0 < d := Nat.pos_of_ne_zero zero
    have complete : d*q+r = n := Nat.div_add_mod n d
    have short : r < d := Nat.mod_lt n positive
    have room : r+(left+1) = d := by dsimp only [left]; omega
    have start : steinerUnaryQuotientMachine.step (quotientCfg (some .start) (quotientTallies n) (quotientTallies d) [] []) =
        some (quotientCfg (some .divide) (quotientTallies n) (quotientTallies d) [] []) := by
      obtain ⟨prior,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
      exact quotientStart_positive _ _
    have groups := quotientGroups q d r []
    rw [complete,List.append_nil] at groups
    have remainder := quotientShort r left q
    rw [room] at remainder
    have run := quotientThen (quotientThen (quotientThen read (quotientOne start)) groups) remainder
    refine quotientRelax run ?_
    have count : q ≤ n := Nat.div_le_self n d
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega

/-- The natural quotient has a linear native transition polynomial. -/
noncomputable def steinerUnaryQuotientMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryQuotient id steinerUnaryQuotientAnswer where
  tm := steinerUnaryQuotientMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 6*Polynomial.X+Polynomial.C 8
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_C_mul,Polynomial.eval_C,
      Polynomial.eval_X] using steinerUnaryQuotientMachine_run request

end OnlineReachabilityPreservers
