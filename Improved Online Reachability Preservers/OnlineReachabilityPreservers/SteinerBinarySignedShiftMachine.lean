import OnlineReachabilityPreservers.SteinerBinaryFlowAugmentWork
import OnlineReachabilityPreservers.SteinerStackReturn

/-! Add or subtract one in the signed binary representation used by flow updates. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private def signedShiftCarry (grow bit carry : Bool) : Bool :=
  if grow then bit && carry else !bit && carry

private def signedShiftDigits (grow : Bool) : List Bool → Bool → List Bool × Bool
  | [],carry => ([],carry)
  | bit::bits,carry =>
    let result := signedShiftDigits grow bits (signedShiftCarry grow bit carry)
    (Bool.xor bit carry::result.1,result.2)

private theorem signedShiftDigits_noCarry (grow : Bool) (word : List Bool) :
    signedShiftDigits grow word false = (word,false) := by
  induction word with
  | nil => rfl
  | cons bit word ih =>
    cases grow <;> cases bit <;> simp only [signedShiftDigits,signedShiftCarry,ite_true,ite_false,
      Bool.false_eq_true,Bool.not_false,Bool.not_true,Bool.false_and,Bool.true_and,ih] <;> rfl

private theorem signedShiftDigits_length (grow : Bool) (word : List Bool) (carry : Bool) :
    (signedShiftDigits grow word carry).1.length = word.length := by
  induction word generalizing carry with
  | nil => rfl
  | cons bit tail ih =>
    simp only [signedShiftDigits,List.length_cons,ih]

private theorem signedShiftDigits_add (word : List Bool) (carry : Bool) :
    let result := signedShiftDigits true word carry
    result.1++(if result.2 then [true] else []) = (addBinaryWordsWithWork word [] carry).1 := by
  induction word generalizing carry with
  | nil => cases carry <;> simp [signedShiftDigits,addBinaryWordsWithWork]
  | cons bit tail ih =>
    have next := ih (signedShiftCarry true bit carry)
    rw [addBinaryWordsWithWork]
    change Bool.xor bit carry::((signedShiftDigits true tail (signedShiftCarry true bit carry)).1++
        (if (signedShiftDigits true tail (signedShiftCarry true bit carry)).2 then [true] else [])) = _
    rw [next]
    cases bit <;> cases carry <;> rfl

private theorem signedShiftDigits_sub (word : List Bool) :
    (signedShiftDigits false word true).1 = (binaryDecrementWithWork word).1 := by
  induction word with
  | nil => rfl
  | cons bit tail ih =>
    cases bit with
    | false =>
      change true::(signedShiftDigits false tail true).1 = true::(binaryDecrementWithWork tail).1
      rw [ih]
    | true =>
      change false::(signedShiftDigits false tail false).1 = false::tail
      rw [signedShiftDigits_noCarry]

private theorem signedShiftDigits_zero (word : List Bool) :
    (signedShiftDigits false word true).2 = (binaryZeroWithWork word).1 := by
  induction word with
  | nil => rfl
  | cons bit tail ih =>
    cases bit with
    | false => exact ih
    | true =>
      change (signedShiftDigits false tail false).2 = false
      rw [signedShiftDigits_noCarry]

private def signedShiftFinishWord (grow sign carry : Bool) (digits : List Bool) : BinarySignedWord :=
  if grow then ⟨sign,digits++(if carry then [true] else [])⟩
  else if carry then ⟨!sign,[true]⟩ else ⟨sign,digits⟩

private theorem signedShiftFinishWord_exact (flow : BinarySignedWord) (increase : Bool) :
    let grow := decide (increase = !flow.negative)
    let result := signedShiftDigits grow flow.magnitude true
    signedShiftFinishWord grow flow.negative result.2 result.1 = (shiftBinaryFlowWithWork flow increase).1 := by
  by_cases grows : increase = !flow.negative
  · simp only [signedShiftFinishWord,shiftBinaryFlowWithWork,grows,decide_true,ite_true,signedShiftDigits_add]
  · simp only [signedShiftFinishWord,shiftBinaryFlowWithWork,grows,decide_false,Bool.false_eq_true,ite_false,
      signedShiftDigits_zero,signedShiftDigits_sub]
    cases (binaryZeroWithWork flow.magnitude).1 <;> rfl

/-- A sign bit followed by the original least-significant-bit-first magnitude. -/
def encodeSteinerBinarySignedShiftWord (word : BinarySignedWord) : List (Option Bool) :=
  some word.negative::word.magnitude.map some

/-- Supply the direction before the signed flow word. -/
def encodeSteinerBinarySignedShift (flow : BinarySignedWord) (increase : Bool) : List (Option Bool) :=
  some increase::encodeSteinerBinarySignedShiftWord flow

def steinerBinarySignedShiftAnswer (flow : BinarySignedWord) (increase : Bool) : List (Option Bool) :=
  encodeSteinerBinarySignedShiftWord (shiftBinaryFlowWithWork flow increase).1

private inductive SignedShiftLabel where
  | direction | sign (increase : Bool) | digit (grow sign carry : Bool) | restore (sign : Bool) | discard (sign : Bool)
  deriving Fintype

private abbrev SignedShiftRegister := Option (Option Bool)
private abbrev SignedShiftCode := StackMachineTag.Program (Fin 2) (Option Bool) SignedShiftLabel SignedShiftRegister

private def signedShiftNext (label : SignedShiftLabel) : SignedShiftCode :=
  load (fun _ => none) (goto fun _ => label)
private def signedShiftStop : SignedShiftCode := load (fun _ => none) halt
private def signedShiftPop (port : Fin 2) (rest : SignedShiftCode) : SignedShiftCode :=
  pop port (fun _ observed => observed) rest
private def signedShiftObservedBit (seen : SignedShiftRegister) : Bool := seen.join.getD false

private def signedShiftSignReady (increase sign : Bool) : SignedShiftLabel :=
  .digit (decide (increase = !sign)) sign true

private def signedShiftDigitCode (grow sign carry bit : Bool) : SignedShiftCode :=
  push 1 (fun _ => some (Bool.xor bit carry)) (signedShiftNext (.digit grow sign (signedShiftCarry grow bit carry)))

private def signedShiftEndCode (grow sign carry : Bool) : SignedShiftCode :=
  match grow,carry with
  | true,true => push 1 (fun _ => some true) (signedShiftNext (.restore sign))
  | false,true => signedShiftNext (.discard sign)
  | _,false => signedShiftNext (.restore sign)

private def signedShiftProgram : SignedShiftLabel → SignedShiftCode
  | .direction => signedShiftPop 0 <| branch signedShiftObservedBit
      (signedShiftNext (.sign true)) (signedShiftNext (.sign false))
  | .sign increase => signedShiftPop 0 <| branch signedShiftObservedBit
      (signedShiftNext (signedShiftSignReady increase true)) (signedShiftNext (signedShiftSignReady increase false))
  | .digit grow sign carry => signedShiftPop 0 <| branch Option.isSome
      (branch signedShiftObservedBit (signedShiftDigitCode grow sign carry true) (signedShiftDigitCode grow sign carry false))
      (signedShiftEndCode grow sign carry)
  | .restore sign => signedShiftPop 1 <| branch Option.isSome
      (push 0 (fun seen => seen.getD none) (signedShiftNext (.restore sign)))
      (push 0 (fun _ => some sign) signedShiftStop)
  | .discard sign => signedShiftPop 1 <| branch Option.isSome
      (signedShiftNext (.discard sign))
      (push 0 (fun _ => some true) (push 0 (fun _ => some (!sign)) signedShiftStop))

/-- Scan the magnitude with a carry or borrow, keeping the original
word order. A borrow from zero flips the sign and writes one. -/
abbrev steinerBinarySignedShiftMachine : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Option Bool
  Λ := SignedShiftLabel
  main := .direction
  σ := SignedShiftRegister
  initialState := none
  m := signedShiftProgram

private def signedShiftTapes (live archive : List (Option Bool)) : Fin 2 → List (Option Bool) := ![live,archive]

private def signedShiftCfg (label : Option SignedShiftLabel) (live archive : List (Option Bool)) :
    steinerBinarySignedShiftMachine.Cfg := ⟨label,none,signedShiftTapes live archive⟩

private abbrev SignedShiftRun (a b : steinerBinarySignedShiftMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerBinarySignedShiftMachine.step a (some b) time

private def signedShiftOne {a b : steinerBinarySignedShiftMachine.Cfg}
    (move : steinerBinarySignedShiftMachine.step a = some b) : SignedShiftRun a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩

private def signedShiftThen {a b c : steinerBinarySignedShiftMachine.Cfg} {x y : ℕ}
    (first : SignedShiftRun a b x) (second : SignedShiftRun b c y) : SignedShiftRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def signedShiftWithin {a b : steinerBinarySignedShiftMachine.Cfg} {x y : ℕ}
    (run : SignedShiftRun a b x) (fits : x ≤ y) : SignedShiftRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem signedShiftWrite0 (live archive word : List (Option Bool)) :
    Function.update (signedShiftTapes live archive) 0 word = signedShiftTapes word archive := by
  funext i
  fin_cases i <;> rfl

private theorem signedShiftWrite1 (live archive word : List (Option Bool)) :
    Function.update (signedShiftTapes live archive) 1 word = signedShiftTapes live word := by
  funext i
  fin_cases i <;> rfl

private theorem signedShiftInit (word : List (Option Bool)) :
    initList steinerBinarySignedShiftMachine word = signedShiftCfg (some .direction) word [] := by
  apply congrArg (fun stk : Fin 2 → List (Option Bool) =>
    (⟨some .direction,none,stk⟩ : steinerBinarySignedShiftMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem signedShiftHalt (word : List (Option Bool)) :
    haltList steinerBinarySignedShiftMachine word = signedShiftCfg none word [] := by
  apply congrArg (fun stk : Fin 2 → List (Option Bool) => (⟨none,none,stk⟩ : steinerBinarySignedShiftMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem signedShiftDirection (increase : Bool) (live : List (Option Bool)) :
    steinerBinarySignedShiftMachine.step (signedShiftCfg (some .direction) (some increase::live) []) =
      some (signedShiftCfg (some (.sign increase)) live []) := by
  cases increase <;>
    change some (⟨some (.sign _),none,Function.update (signedShiftTapes _ []) 0 live⟩ :
      steinerBinarySignedShiftMachine.Cfg) = _ <;>
    rw [signedShiftWrite0] <;> rfl

private theorem signedShiftSign (increase negative : Bool) (live : List (Option Bool)) :
    steinerBinarySignedShiftMachine.step (signedShiftCfg (some (.sign increase)) (some negative::live) []) =
      some (signedShiftCfg (some (signedShiftSignReady increase negative)) live []) := by
  cases negative <;>
    change some (⟨some (signedShiftSignReady increase _),none,Function.update (signedShiftTapes _ []) 0 live⟩ :
      steinerBinarySignedShiftMachine.Cfg) = _ <;>
    rw [signedShiftWrite0] <;> rfl

private theorem signedShiftNextDigit (grow negative carry bit : Bool) (live archive : List (Option Bool)) :
    steinerBinarySignedShiftMachine.step (signedShiftCfg (some (.digit grow negative carry)) (some bit::live) archive) =
      some (signedShiftCfg (some (.digit grow negative (signedShiftCarry grow bit carry))) live
        (some (Bool.xor bit carry)::archive)) := by
  cases bit <;>
    change some (⟨some (.digit grow negative (signedShiftCarry grow _ carry)),none,Function.update (Function.update
      (signedShiftTapes _ archive) 0 live) 1 (some (Bool.xor _ carry)::archive)⟩ : steinerBinarySignedShiftMachine.Cfg) = _ <;>
    rw [signedShiftWrite0,signedShiftWrite1] <;> rfl

private def signedShiftScan (grow negative carry : Bool) (bits : List Bool) (archive : List (Option Bool)) :
    let result := signedShiftDigits grow bits carry
    SignedShiftRun (signedShiftCfg (some (.digit grow negative carry)) (bits.map some) archive)
      (signedShiftCfg (some (.digit grow negative result.2)) [] ((result.1.map some).reverse++archive)) bits.length := by
  induction bits generalizing carry archive with
  | nil => exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons bit bits ih =>
    have one := signedShiftOne (signedShiftNextDigit grow negative carry bit (bits.map some) archive)
    have rest := ih (signedShiftCarry grow bit carry) (some (Bool.xor bit carry)::archive)
    have all := signedShiftThen one rest
    simpa only [signedShiftDigits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_comm] using all

private def signedShiftTransferCfg (discard sign : Bool) (live archive : List (Option Bool)) :
    steinerBinarySignedShiftMachine.Cfg :=
  signedShiftCfg (some (if discard then .discard sign else .restore sign)) live archive

private def signedShiftTransferAnswer (discard sign : Bool) (live archive : List (Option Bool)) : List (Option Bool) :=
  if discard then some (!sign)::some true::live else some sign::(archive.reverse++live)

private theorem signedShiftTransferMore (discard sign : Bool) (first : Option Bool) (live archive : List (Option Bool)) :
    steinerBinarySignedShiftMachine.step (signedShiftTransferCfg discard sign live (first::archive)) =
      some (signedShiftTransferCfg discard sign (if discard then live else first::live) archive) := by
  cases discard with
  | false =>
    change some (⟨some (.restore sign),none,Function.update (Function.update (signedShiftTapes live (first::archive))
      1 archive) 0 (first::live)⟩ : steinerBinarySignedShiftMachine.Cfg) = _
    rw [signedShiftWrite1,signedShiftWrite0]
    rfl
  | true =>
    change some (⟨some (.discard sign),none,Function.update (signedShiftTapes live (first::archive)) 1 archive⟩ :
      steinerBinarySignedShiftMachine.Cfg) = _
    rw [signedShiftWrite1]
    rfl

private theorem signedShiftTransferLast (discard sign : Bool) (live : List (Option Bool)) :
    steinerBinarySignedShiftMachine.step (signedShiftTransferCfg discard sign live []) =
      some (signedShiftCfg none (signedShiftTransferAnswer discard sign live []) []) := by
  cases discard with
  | false =>
    change some (⟨none,none,Function.update (Function.update (signedShiftTapes live []) 1 []) 0 (some sign::live)⟩ :
      steinerBinarySignedShiftMachine.Cfg) = _
    rw [signedShiftWrite1,signedShiftWrite0]
    rfl
  | true =>
    change some (⟨none,none,Function.update (Function.update (Function.update (signedShiftTapes live []) 1 [])
      0 (some true::live)) 0 (some (!sign)::some true::live)⟩ : steinerBinarySignedShiftMachine.Cfg) = _
    rw [signedShiftWrite1,signedShiftWrite0,signedShiftWrite0]
    rfl

private def signedShiftTransfer (discard sign : Bool) (live archive : List (Option Bool)) :
    SignedShiftRun (signedShiftTransferCfg discard sign live archive)
      (signedShiftCfg none (signedShiftTransferAnswer discard sign live archive) []) (archive.length+1) := by
  induction archive generalizing live with
  | nil => exact signedShiftOne (signedShiftTransferLast discard sign live)
  | cons first archive ih =>
    have step := signedShiftOne (signedShiftTransferMore discard sign first live archive)
    have rest := ih (if discard then live else first::live)
    have trace := signedShiftThen step rest
    cases discard <;>
      simpa only [signedShiftTransferAnswer,Bool.false_eq_true,ite_false,ite_true,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.nil_append,List.length_cons,Nat.add_comm] using trace

private def signedShiftEndArchive (grow carry : Bool) (archive : List (Option Bool)) : List (Option Bool) :=
  if grow && carry then some true::archive else archive

private theorem signedShiftEndStep (grow sign carry : Bool) (archive : List (Option Bool)) :
    steinerBinarySignedShiftMachine.step (signedShiftCfg (some (.digit grow sign carry)) [] archive) =
      some (signedShiftTransferCfg (!grow && carry) sign [] (signedShiftEndArchive grow carry archive)) := by
  cases grow <;> cases carry
  · change some (⟨some (.restore sign),none,Function.update (signedShiftTapes [] archive) 0 []⟩ :
      steinerBinarySignedShiftMachine.Cfg) = _
    rw [signedShiftWrite0]
    rfl
  · change some (⟨some (.discard sign),none,Function.update (signedShiftTapes [] archive) 0 []⟩ :
      steinerBinarySignedShiftMachine.Cfg) = _
    rw [signedShiftWrite0]
    rfl
  · change some (⟨some (.restore sign),none,Function.update (signedShiftTapes [] archive) 0 []⟩ :
      steinerBinarySignedShiftMachine.Cfg) = _
    rw [signedShiftWrite0]
    rfl
  · change some (⟨some (.restore sign),none,Function.update (Function.update (signedShiftTapes [] archive) 0 [])
      1 (some true::archive)⟩ : steinerBinarySignedShiftMachine.Cfg) = _
    rw [signedShiftWrite0,signedShiftWrite1]
    rfl

private def signedShiftFinishRun (grow sign carry : Bool) (digits : List Bool) :
    SignedShiftRun (signedShiftCfg (some (.digit grow sign carry)) [] (digits.map some).reverse)
      (signedShiftCfg none (encodeSteinerBinarySignedShiftWord (signedShiftFinishWord grow sign carry digits)) [])
      (digits.length+3) := by
  let archive := (digits.map some).reverse
  let ready := signedShiftEndArchive grow carry archive
  let drop := !grow && carry
  have endDigits := signedShiftOne (signedShiftEndStep grow sign carry archive)
  have flush := signedShiftTransfer drop sign [] ready
  have all := signedShiftThen endDigits flush
  have formatted : signedShiftTransferAnswer drop sign [] ready =
      encodeSteinerBinarySignedShiftWord (signedShiftFinishWord grow sign carry digits) := by
    cases grow <;> cases carry <;>
      simp [signedShiftTransferAnswer,drop,ready,archive,signedShiftEndArchive,signedShiftFinishWord,encodeSteinerBinarySignedShiftWord]
  rw [formatted] at all
  apply signedShiftWithin all
  have fits : ready.length ≤ digits.length+1 := by
    cases grow <;> cases carry <;> simp [ready,signedShiftEndArchive,archive]
  omega

/-- The signed result, including growth by one high bit, fits in the
original direction-and-flow frame. -/
theorem steinerBinarySignedShiftAnswer_length_le (flow : BinarySignedWord) (increase : Bool) :
    (steinerBinarySignedShiftAnswer flow increase).length ≤ (encodeSteinerBinarySignedShift flow increase).length := by
  have size := (shiftBinaryFlowWithWork_spec flow increase).2.1
  simp only [steinerBinarySignedShiftAnswer,encodeSteinerBinarySignedShift,encodeSteinerBinarySignedShiftWord,
    List.length_cons,List.length_map]
  omega

/-- The native machine returns the exact signed word of the metered
unit update, with linear time in the supplied word length. -/
def steinerBinarySignedShiftMachine_run (flow : BinarySignedWord) (increase : Bool) :
    let input := encodeSteinerBinarySignedShift flow increase
    TM2OutputsInTime steinerBinarySignedShiftMachine input (some (steinerBinarySignedShiftAnswer flow increase))
      (2*input.length+1) := by
  let grow := decide (increase = !flow.negative)
  let magnitude := flow.magnitude
  let result := signedShiftDigits grow magnitude true
  have first := signedShiftOne (signedShiftDirection increase (encodeSteinerBinarySignedShiftWord flow))
  have sign := signedShiftOne (signedShiftSign increase flow.negative (magnitude.map some))
  have digits := signedShiftScan grow flow.negative true magnitude []
  simp only [List.append_nil] at digits
  have finish := signedShiftFinishRun grow flow.negative result.2 result.1
  have shaped := signedShiftFinishWord_exact flow increase
  change signedShiftFinishWord grow flow.negative result.2 result.1 = (shiftBinaryFlowWithWork flow increase).1 at shaped
  rw [shaped] at finish
  have all := signedShiftThen (signedShiftThen (signedShiftThen first sign) digits) finish
  change SignedShiftRun (initList steinerBinarySignedShiftMachine (encodeSteinerBinarySignedShift flow increase))
    (haltList steinerBinarySignedShiftMachine (steinerBinarySignedShiftAnswer flow increase)) _
  rw [signedShiftInit,signedShiftHalt]
  apply signedShiftWithin all
  change 1+1+magnitude.length+(result.1.length+3) ≤ 2*(some increase::some flow.negative::magnitude.map some).length+1
  have length : result.1.length = magnitude.length := signedShiftDigits_length grow magnitude true
  simp only [List.length_cons,List.length_map]
  omega

/-- The input includes the direction bit, sign bit, and all digits. -/
noncomputable def steinerBinarySignedShiftMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : BinarySignedWord × Bool => encodeSteinerBinarySignedShift input.1 input.2)
      id (fun input => steinerBinarySignedShiftAnswer input.1 input.2) where
  tm := steinerBinarySignedShiftMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2*Polynomial.X+Polynomial.C 1
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerBinarySignedShiftMachine_run input.1 input.2

end OnlineReachabilityPreservers
