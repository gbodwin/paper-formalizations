import OnlineReachabilityPreservers.SteinerBinaryThinSampleWork
import OnlineReachabilityPreservers.SteinerUnaryProductMachine

/-! Convert unary graph weights and scales to exact little-endian words. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private theorem unaryWordBits {n : ℕ} (positive : 0 < n) : n.bits = n.bodd::n.div2.bits := by
  have expand := Nat.bit_bodd_div2 n
  have nonzero : n.div2 = 0 → n.bodd = true := by
    intro divZero
    have decomp := Nat.bodd_add_div2 n
    rw [divZero,Nat.mul_zero,Nat.add_zero] at decomp
    cases h : n.bodd <;> simp_all
  exact (congrArg Nat.bits expand.symm).trans (Nat.bits_append_bit n.div2 n.bodd nonzero)

/-- The native low-first word is the metered word at its exact bit width. -/
theorem steinerUnaryBinaryWord_metered (n : ℕ) :
    n.bits = (encodeBoundedNatWithBinaryWork n n.size).1 := by
  cases n with
  | zero => simp [encodeBoundedNatWithBinaryWork]
  | succ n =>
    have positive : 0 < n+1 := Nat.succ_pos _
    have bits := unaryWordBits positive
    have width : (n+1).size = (n+1).div2.size+1 := by
      rw [← Nat.size_eq_bits_len (n+1),← Nat.size_eq_bits_len (n+1).div2,bits,List.length_cons]
    rw [bits,width,encodeBoundedNatWithBinaryWork,steinerUnaryBinaryWord_metered (n+1).div2]
termination_by n
decreasing_by rw [Nat.div2_val]; omega

/-- The native word has exactly the unary input's value. -/
theorem steinerUnaryBinaryWord_value (n : ℕ) : binaryWordValue n.bits = n := by
  rw [steinerUnaryBinaryWord_metered]
  exact (encodeBoundedNatWithBinaryWork_spec n n.size (Nat.lt_size_self n)).1

private inductive UnaryWordLabel where
  | start (side : Bool)
  | halve (side odd : Bool)
  | returnResult
  deriving Fintype

private abbrev UnaryWordCode := TM2.Stmt (fun _ : Fin 4 => Bool) UnaryWordLabel (Option Bool)

private def unaryWordFrom : Bool → Fin 4
  | false => 0
  | true => 1

private def unaryWordNext (label : UnaryWordLabel) : UnaryWordCode :=
  load (fun _ => none) (goto fun _ => label)

private def unaryWordRead (port : Fin 4) (next : UnaryWordCode) : UnaryWordCode :=
  pop port (fun _ bit => bit) next

private def unaryWordProgram : UnaryWordLabel → UnaryWordCode
  | .start side => unaryWordRead (unaryWordFrom side) <|
    branch Option.isSome (unaryWordNext (.halve side true)) (unaryWordNext .returnResult)
  | .halve side odd => unaryWordRead (unaryWordFrom side) <|
    branch Option.isSome
      (if odd then push (unaryWordFrom (!side)) (fun _ => true) (unaryWordNext (.halve side false))
        else unaryWordNext (.halve side true))
      (push 2 (fun _ => odd) (unaryWordNext (.start (!side))))
  | .returnResult => unaryWordRead 2 <|
    branch Option.isSome
      (push 3 (fun bit => bit.getD false) (unaryWordNext .returnResult))
      (load (fun _ => none) halt)

/-- Alternate unary halving stacks, save each remainder and return the low bit first. -/
abbrev steinerUnaryBinaryWordMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ _ := Bool
  Λ := UnaryWordLabel
  main := .start false
  σ := Option Bool
  initialState := none
  m := unaryWordProgram

private def unaryWordCfg (label : Option UnaryWordLabel) (side : Bool) (current half reversed answer : List Bool) :
    steinerUnaryBinaryWordMachine.Cfg :=
  ⟨label,none,if side then ![half,current,reversed,answer] else ![current,half,reversed,answer]⟩

private theorem unaryWordWrite0 (a b c d new : List Bool) :
    Function.update (![a,b,c,d] : Fin 4 → List Bool) 0 new = ![new,b,c,d] := by
  funext i; fin_cases i <;> simp [Function.update]

private theorem unaryWordWrite1 (a b c d new : List Bool) :
    Function.update (![a,b,c,d] : Fin 4 → List Bool) 1 new = ![a,new,c,d] := by
  funext i; fin_cases i <;> simp [Function.update]

private theorem unaryWordWrite2 (a b c d new : List Bool) :
    Function.update (![a,b,c,d] : Fin 4 → List Bool) 2 new = ![a,b,new,d] := by
  funext i; fin_cases i <;> simp [Function.update]

private theorem unaryWordWrite3 (a b c d new : List Bool) :
    Function.update (![a,b,c,d] : Fin 4 → List Bool) 3 new = ![a,b,c,new] := by
  funext i; fin_cases i <;> simp [Function.update]

private abbrev UnaryWordRun (a b : steinerUnaryBinaryWordMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryBinaryWordMachine.step a (some b) time

private def unaryWordOne {a b : steinerUnaryBinaryWordMachine.Cfg}
    (step : steinerUnaryBinaryWordMachine.step a = some b) : UnaryWordRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def unaryWordThen {a b c : steinerUnaryBinaryWordMachine.Cfg} {x y : ℕ}
    (first : UnaryWordRun a b x) (rest : UnaryWordRun b c y) : UnaryWordRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first rest

private def unaryWordWithin {a b : steinerUnaryBinaryWordMachine.Cfg} {x y : ℕ}
    (run : UnaryWordRun a b x) (fits : x ≤ y) : UnaryWordRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem unaryWordStart (side : Bool) (input reversed answer : List Bool) :
    steinerUnaryBinaryWordMachine.step (unaryWordCfg (some (.start side)) side (true::input) [] reversed answer) =
      some (unaryWordCfg (some (.halve side true)) side input [] reversed answer) := by
  cases side <;>
    simp [FinTM2.step,steinerUnaryBinaryWordMachine,unaryWordCfg,TM2.step,TM2.stepAux,unaryWordProgram,unaryWordRead,
      unaryWordFrom,unaryWordNext,unaryWordWrite0,unaryWordWrite1] <;> rfl

private theorem unaryWordStartEnd (side : Bool) (reversed answer : List Bool) :
    steinerUnaryBinaryWordMachine.step (unaryWordCfg (some (.start side)) side [] [] reversed answer) =
      some (unaryWordCfg (some .returnResult) false [] [] reversed answer) := by
  cases side <;>
    simp [FinTM2.step,steinerUnaryBinaryWordMachine,unaryWordCfg,TM2.step,TM2.stepAux,unaryWordProgram,unaryWordRead,
      unaryWordFrom,unaryWordNext,unaryWordWrite0,unaryWordWrite1] <;> rfl

private theorem unaryWordEven (side : Bool) (input half reversed answer : List Bool) :
    steinerUnaryBinaryWordMachine.step (unaryWordCfg (some (.halve side false)) side (true::input) half reversed answer) =
      some (unaryWordCfg (some (.halve side true)) side input half reversed answer) := by
  cases side <;>
    simp [FinTM2.step,steinerUnaryBinaryWordMachine,unaryWordCfg,TM2.step,TM2.stepAux,unaryWordProgram,unaryWordRead,
      unaryWordFrom,unaryWordNext,unaryWordWrite0,unaryWordWrite1] <;> rfl

private theorem unaryWordOdd (side : Bool) (input half reversed answer : List Bool) :
    steinerUnaryBinaryWordMachine.step (unaryWordCfg (some (.halve side true)) side (true::input) half reversed answer) =
      some (unaryWordCfg (some (.halve side false)) side input (true::half) reversed answer) := by
  cases side <;>
    simp [FinTM2.step,steinerUnaryBinaryWordMachine,unaryWordCfg,TM2.step,TM2.stepAux,unaryWordProgram,unaryWordRead,
      unaryWordFrom,unaryWordNext,unaryWordWrite0,unaryWordWrite1] <;> rfl

private theorem unaryWordSwap (side odd : Bool) (half reversed answer : List Bool) :
    steinerUnaryBinaryWordMachine.step (unaryWordCfg (some (.halve side odd)) side [] half reversed answer) =
      some (unaryWordCfg (some (.start (!side))) (!side) half [] (odd::reversed) answer) := by
  cases side <;> cases odd <;>
    simp [FinTM2.step,steinerUnaryBinaryWordMachine,unaryWordCfg,TM2.step,TM2.stepAux,unaryWordProgram,unaryWordRead,
      unaryWordFrom,unaryWordNext,unaryWordWrite0,unaryWordWrite1,unaryWordWrite2] <;> rfl

private theorem unaryWordReturnOne (bit : Bool) (reversed answer : List Bool) :
    steinerUnaryBinaryWordMachine.step (unaryWordCfg (some .returnResult) false [] [] (bit::reversed) answer) =
      some (unaryWordCfg (some .returnResult) false [] [] reversed (bit::answer)) := by
  simp [FinTM2.step,steinerUnaryBinaryWordMachine,unaryWordCfg,TM2.step,TM2.stepAux,unaryWordProgram,unaryWordRead,
    unaryWordNext,unaryWordWrite2,unaryWordWrite3]
  rfl

private theorem unaryWordReturnEnd (answer : List Bool) :
    steinerUnaryBinaryWordMachine.step (unaryWordCfg (some .returnResult) false [] [] [] answer) =
      some (unaryWordCfg none false [] [] [] answer) := by
  simp [FinTM2.step,steinerUnaryBinaryWordMachine,unaryWordCfg,TM2.step,TM2.stepAux,unaryWordProgram,unaryWordRead,
    unaryWordWrite2]
  rfl

private abbrev unaryWordTallies := encodeSteinerUnaryProductCount

private theorem unaryWordParity (n : ℕ) : (n % 2 == 1) = n.bodd := by
  have equation := Nat.bodd_add_div2 n
  rw [Nat.div2_val] at equation
  cases parity : n.bodd with
  | false =>
    rw [parity,Bool.toNat_false] at equation
    simp only [show n%2 = 0 by omega]
    rfl
  | true =>
    rw [parity,Bool.toNat_true] at equation
    simp only [show n%2 = 1 by omega]
    rfl

private def unaryWordHalve (side odd : Bool) (n half : ℕ) (reversed answer : List Bool) :
    UnaryWordRun (unaryWordCfg (some (.halve side odd)) side (unaryWordTallies n) (unaryWordTallies half) reversed answer)
      (unaryWordCfg (some (.start (!side))) (!side) (unaryWordTallies (half+(n+odd.toNat)/2)) []
        (((n+odd.toNat)%2 == 1)::reversed) answer) (n+1) := by
  induction n generalizing odd half with
  | zero => cases odd <;> exact unaryWordOne (unaryWordSwap side _ _ reversed answer)
  | succ n ih =>
    cases odd with
    | false =>
      have all := unaryWordThen (unaryWordOne (unaryWordEven side (unaryWordTallies n) (unaryWordTallies half) reversed answer))
        (ih true half)
      simpa only [encodeSteinerUnaryProductCount,List.replicate_succ,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,Nat.add_left_comm]
        using all
    | true =>
      have all := unaryWordThen (unaryWordOne (unaryWordOdd side (unaryWordTallies n) (unaryWordTallies half) reversed answer))
        (ih false (half+1))
      have count : half+1+(n+false.toNat)/2 = half+(n+1+true.toNat)/2 := by
        simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
        omega
      have parity : (n+false.toNat)%2 = (n+1+true.toNat)%2 := by
        simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
        omega
      rw [count,parity] at all
      simpa only [encodeSteinerUnaryProductCount,List.replicate_succ,Nat.add_left_comm] using all

private def unaryWordEvaluate (n : ℕ) (side : Bool) (reversed answer : List Bool) :
    UnaryWordRun (unaryWordCfg (some (.start side)) side (unaryWordTallies n) [] reversed answer)
      (unaryWordCfg (some .returnResult) false [] [] (n.bits.reverse++reversed) answer) (3*n+1) := by
  cases n with
  | zero => simpa [encodeSteinerUnaryProductCount] using unaryWordOne (unaryWordStartEnd side reversed answer)
  | succ n =>
    have first := unaryWordOne (unaryWordStart side (unaryWordTallies n) reversed answer)
    have half := unaryWordHalve side true n 0 reversed answer
    simp only [Bool.toNat_true,Nat.zero_add,unaryWordParity] at half
    have tail := unaryWordEvaluate (n+1).div2 (!side) ((n+1).bodd::reversed) answer
    have shape := unaryWordBits (show 0 < n+1 by omega)
    have frame : (n+1).div2.bits.reverse++(n+1).bodd::reversed = (n+1).bits.reverse++reversed := by
      rw [shape]
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    have pass := unaryWordThen (unaryWordThen first half) tail
    rw [frame] at pass
    simpa only [encodeSteinerUnaryProductCount,List.replicate_succ] using
      unaryWordWithin pass (y := 3*(n+1)+1) (by rw [Nat.div2_val]; omega)
termination_by n
decreasing_by rw [Nat.div2_val]; omega

private def unaryWordReturn (reversed answer : List Bool) :
    UnaryWordRun (unaryWordCfg (some .returnResult) false [] [] reversed answer)
      (unaryWordCfg none false [] [] [] (reversed.reverse++answer)) (reversed.length+1) := by
  induction reversed generalizing answer with
  | nil => exact unaryWordOne (unaryWordReturnEnd answer)
  | cons bit rest ih =>
    have run := unaryWordThen (unaryWordOne (unaryWordReturnOne bit rest answer)) (ih (bit::answer))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm,Nat.add_assoc]
      using run

private theorem unaryWordInit (word : List Bool) :
    initList steinerUnaryBinaryWordMachine word = unaryWordCfg (some (.start false)) false word [] [] [] := by
  apply congrArg (fun stk : Fin 4 → List Bool => (⟨some (.start false),none,stk⟩ : steinerUnaryBinaryWordMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem unaryWordHalt (word : List Bool) :
    haltList steinerUnaryBinaryWordMachine word = unaryWordCfg none false [] [] [] word := by
  apply congrArg (fun stk : Fin 4 → List Bool => (⟨none,none,stk⟩ : steinerUnaryBinaryWordMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- A unary value n yields its exact binary word in at most 4n+2 native transitions. -/
def steinerUnaryBinaryWordMachine_run (n : ℕ) :
    TM2OutputsInTime steinerUnaryBinaryWordMachine (encodeSteinerUnaryProductCount n) (some n.bits) (4*n+2) := by
  have read := unaryWordEvaluate n false [] []
  rw [List.append_nil] at read
  have returnWord := unaryWordReturn n.bits.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at returnWord
  have run := unaryWordThen read returnWord
  have length : n.bits.length ≤ n := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (Nat.lt_two_pow_self)
  change UnaryWordRun (initList _ _) (haltList _ _) _
  rw [unaryWordInit,unaryWordHalt]
  exact unaryWordWithin run (by omega)

/-- The converter has a linear transition polynomial in the unary input length. -/
noncomputable def steinerUnaryBinaryWordMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryProductCount id Nat.bits where
  tm := steinerUnaryBinaryWordMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 4*Polynomial.X+Polynomial.C 2
  outputsFun n := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_C_mul,Polynomial.eval_X,
      Polynomial.eval_C,encodeSteinerUnaryProductCount,List.length_replicate] using steinerUnaryBinaryWordMachine_run n

end OnlineReachabilityPreservers
