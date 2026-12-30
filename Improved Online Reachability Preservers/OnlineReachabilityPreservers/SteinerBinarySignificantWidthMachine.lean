import OnlineReachabilityPreservers.SteinerBinaryArithmetic
import OnlineReachabilityPreservers.SteinerStackPrefixMove

/-! Read the significant width of a low-first binary word, including padded words. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private theorem significantValue_append_zero (word : List Bool) :
    binaryWordValue (word++[false]) = binaryWordValue word := by
  induction word with
  | nil => rfl
  | cons bit rest ih => simp only [List.cons_append,binaryWordValue,ih]

private theorem significantWidth_high (word : List Bool) :
    (binaryWordValue word.reverse).size = (word.dropWhile (! ·)).length := by
  induction word with
  | nil => rfl
  | cons bit rest ih =>
    cases bit
    · simpa only [List.reverse_cons,significantValue_append_zero,List.dropWhile_cons,Bool.not_false,ite_true] using ih
    · have canonical : CanonicalBinaryWord (rest.reverse++[true]) := Or.inr (by simp)
      rw [List.reverse_cons,binaryWordValue_size_eq_length canonical]
      simp

/-- The native answer uses one unary tally per significant binary position. -/
def steinerBinarySignificantWidthAnswer (word : List Bool) : List Bool :=
  List.replicate (binaryWordValue word).size true

theorem steinerBinarySignificantWidthAnswer_length_le (word : List Bool) :
    (steinerBinarySignificantWidthAnswer word).length ≤ word.length := by
  rw [steinerBinarySignificantWidthAnswer,List.length_replicate]
  exact Nat.size_le.mpr (binaryWordValue_lt_pow word)

private inductive SignificantWidthLabel where
  | reverse | count (taking : Bool)
  deriving Fintype

private abbrev SignificantWidthCode :=
  StackMachineTag.Program (Fin 2) Bool SignificantWidthLabel (Option Bool)

private def significantWidthReverse : StackPrefixMove (Fin 2) Bool SignificantWidthLabel (Option Bool) where
  source := 0
  destination := 1
  apart := by decide
  delimiter := none
  insert := []
  again := .reverse
  after := some (.count false)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def significantWidthNext (taking : Bool) : SignificantWidthCode :=
  load (fun _ => none) (goto fun _ => .count taking)

private def significantWidthProgram : SignificantWidthLabel → SignificantWidthCode
  | .reverse => significantWidthReverse.code
  | .count taking => pop 1 (fun _ seen => seen) <|
      branch Option.isSome
        (branch (fun seen => taking || seen.getD false)
          (push 0 (fun _ => true) (significantWidthNext true))
          (significantWidthNext false))
        (load (fun _ => none) halt)

/-- Reverse the low-first word, skip high zero bits, and count the remaining positions. -/
abbrev steinerBinarySignificantWidthMachine : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := SignificantWidthLabel
  σ := Option Bool
  m := significantWidthProgram
  main := .reverse
  initialState := none

private def significantWidthTapes (output input : List Bool) : Fin 2 → List Bool :=
  fun slot => if slot = 0 then output else input
private def significantWidthCfg (label : Option SignificantWidthLabel) (output input : List Bool) :
    steinerBinarySignificantWidthMachine.Cfg := ⟨label,none,significantWidthTapes output input⟩
private abbrev SignificantWidthRun (a b : steinerBinarySignificantWidthMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerBinarySignificantWidthMachine.step a (some b) clock

private def significantWidthOne {a b : steinerBinarySignificantWidthMachine.Cfg}
    (step : steinerBinarySignificantWidthMachine.step a = some b) : SignificantWidthRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def significantWidthThen {a b c : steinerBinarySignificantWidthMachine.Cfg} {x y : ℕ}
    (first : SignificantWidthRun a b x) (second : SignificantWidthRun b c y) : SignificantWidthRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem significantWidthUpdateOutput (output input word : List Bool) :
    Function.update (significantWidthTapes output input) 0 word = significantWidthTapes word input := by
  funext slot
  fin_cases slot <;> simp [significantWidthTapes,Function.update]

private theorem significantWidthUpdateInput (output input word : List Bool) :
    Function.update (significantWidthTapes output input) 1 word = significantWidthTapes output word := by
  funext slot
  fin_cases slot <;> simp [significantWidthTapes,Function.update]

private def significantWidthRead (taking bit : Bool) (input output : List Bool) :
    let emit := taking || bit
    SignificantWidthRun (significantWidthCfg (some (.count taking)) output (bit::input))
      (significantWidthCfg (some (.count emit)) (if emit then true::output else output) input) 1 := by
  apply significantWidthOne
  change some (TM2.stepAux (significantWidthProgram (.count taking)) none (significantWidthTapes output (bit::input))) = _
  have head : significantWidthTapes output (bit::input) 1 = bit::input := rfl
  have kept : significantWidthTapes output input 0 = output := rfl
  cases taking <;> cases bit <;> unfold significantWidthProgram
  all_goals rw [TM2.stepAux,head,List.head?_cons,List.tail_cons,significantWidthUpdateInput]
  all_goals first
    | change some (TM2.Cfg.mk _ _ (Function.update (significantWidthTapes output input) 0 _)) = _
      rw [kept,significantWidthUpdateOutput]
      rfl
    | rfl

private def significantWidthStop (taking : Bool) (output : List Bool) :
    SignificantWidthRun (significantWidthCfg (some (.count taking)) output []) (significantWidthCfg none output []) 1 := by
  apply significantWidthOne
  change some (TM2.stepAux (significantWidthProgram (.count taking)) none (significantWidthTapes output [])) = _
  have head : significantWidthTapes output [] 1 = [] := rfl
  rw [significantWidthProgram,TM2.stepAux,head,significantWidthUpdateInput]
  rfl

private def significantWidthCount (input output : List Bool) (taking : Bool) :
    let kept := if taking then input else input.dropWhile (! ·)
    SignificantWidthRun (significantWidthCfg (some (.count taking)) output input)
      (significantWidthCfg none (List.replicate kept.length true++output) []) (input.length+1) := by
  induction input generalizing output taking with
  | nil => cases taking <;> exact significantWidthStop _ output
  | cons bit rest ih =>
    let emit := taking || bit
    have first := significantWidthRead taking bit rest output
    have last := ih (if emit then true::output else output) emit
    have run := significantWidthThen first last
    cases taking <;> cases bit
    all_goals
      simpa [emit,List.dropWhile_cons,List.replicate_add,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
        using run

private def significantWidthArchive (word : List Bool) :
    SignificantWidthRun (significantWidthCfg (some .reverse) word [])
      (significantWidthCfg (some (.count false)) [] word.reverse) (word.length+1) := by
  let before := significantWidthTapes word []
  let after := significantWidthTapes [] word.reverse
  have shape : significantWidthReverse.afterTapes word [] before = after := by
    change Function.update (Function.update before (1 : Fin 2) ([]++word.reverse++before 1)) 0 [] = _
    have vacant : before 1 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    exact (congrArg (fun words => Function.update words (0 : Fin 2) [])
      (significantWidthUpdateInput word [] word.reverse)).trans (significantWidthUpdateOutput word word.reverse [])
  have run := significantWidthReverse.runAll (host := significantWidthProgram) rfl word before rfl rfl
  rw [shape] at run
  exact run

/-- In two linear passes, compute the exact significant bit length of any supplied word. -/
def steinerBinarySignificantWidthMachine_run (word : List Bool) :
    TM2OutputsInTime steinerBinarySignificantWidthMachine word (some (steinerBinarySignificantWidthAnswer word))
      (2*word.length+2) := by
  let out := steinerBinarySignificantWidthAnswer word
  have width : (word.reverse.dropWhile (! ·)).length = (binaryWordValue word).size := by
    simpa only [List.reverse_reverse] using (significantWidth_high word.reverse).symm
  have begin := significantWidthArchive word
  have endRun := significantWidthCount word.reverse [] false
  have last : SignificantWidthRun (significantWidthCfg (some (.count false)) [] word.reverse)
      (significantWidthCfg none out []) (word.length+1) := by
    simpa only [Bool.false_eq_true,ite_false,width,List.append_nil,List.length_reverse,out,steinerBinarySignificantWidthAnswer] using endRun
  have run := significantWidthThen begin last
  have initial : initList steinerBinarySignificantWidthMachine word = significantWidthCfg (some .reverse) word [] := by
    apply congrArg (TM2.Cfg.mk (some SignificantWidthLabel.reverse) none)
    funext slot
    fin_cases slot <;> rfl
  have final : haltList steinerBinarySignificantWidthMachine out = significantWidthCfg none out [] := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot
    fin_cases slot <;> rfl
  change EvalsToInTime _ (initList steinerBinarySignificantWidthMachine word) (some (haltList _ out)) _
  rw [initial,final]
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

noncomputable def steinerBinarySignificantWidthMachine_polytime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id steinerBinarySignificantWidthAnswer where
  tm := steinerBinarySignificantWidthMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2*Polynomial.X+Polynomial.C 2
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      using steinerBinarySignificantWidthMachine_run input

end OnlineReachabilityPreservers
