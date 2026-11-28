import OnlineReachabilityPreservers.SteinerSeedRejectionMachine

/-! Build the proposal limit from a unary population before reading the seed tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private def unarySeedMSBValue : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 2^bs.length else 0)+unarySeedMSBValue bs

private theorem unarySeedMSBValue_appendBit (bits : List Bool) (b : Bool) :
    unarySeedMSBValue (bits++[b]) = 2*unarySeedMSBValue bits + b.toNat := by
  induction bits with
  | nil => cases b <;> rfl
  | cons d bits ih =>
    simp only [List.cons_append,unarySeedMSBValue,List.length_append,List.length_singleton,pow_succ,ih]
    cases d
    · simp
    · simp
      omega

private theorem unarySeedMSBValue_nat (n : ℕ) : unarySeedMSBValue n.bits.reverse = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b m canonical ih =>
    rw [Nat.bits_append_bit _ _ canonical,List.reverse_cons,unarySeedMSBValue_appendBit,ih,Nat.bit_val]

private theorem unarySeedMSBValue_ofFn {w : ℕ} (word : Fin w → Bool) :
    unarySeedMSBValue (List.ofFn word) = (uniformBitsEquiv w word).val := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.ofFn_succ]
    simp only [unarySeedMSBValue,List.length_ofFn,ih]
    change _ = (uniformBitsEquiv w (fun i => word i.succ)).val+2^w*(finTwoEquiv.symm (word 0)).val
    cases bit : word 0 <;> simp [finTwoEquiv,Nat.add_comm]

/-- The canonical proposal limit is the natural's bit list in
most-significant-bit-first order, with exactly its bit width. -/
theorem steinerBigEndianNatBits (n : ℕ) :
    List.ofFn ((uniformBitsEquiv n.size).symm (⟨n,Nat.lt_size_self n⟩ : Fin (2^n.size))) = n.bits.reverse := by
  let bits := n.bits.reverse
  have width : bits.length = n.size := by simp [bits,Nat.size_eq_bits_len]
  let word : Fin n.size → Bool := fun i => bits.get (Fin.cast width.symm i)
  have read : List.ofFn word = bits := by
    apply List.ext_getElem
    · simp [width]
    · intro i left right
      simp [word,List.get_eq_getElem]
  have same : uniformBitsEquiv n.size word = ⟨n,Nat.lt_size_self n⟩ := by
    apply Fin.ext
    rw [← unarySeedMSBValue_ofFn,read]
    exact unarySeedMSBValue_nat n
  rw [← same,Equiv.symm_apply_apply,read]

private theorem unarySeedNatBits_step {n : ℕ} (positive : 0 < n) :
    n.bits = n.bodd :: (n/2).bits := by
  have tail : n.div2 = 0 → n.bodd = true := by
    intro zero
    cases h : n.bodd
    · have joined := Nat.bodd_add_div2 n
      simp [h,zero] at joined
      omega
    · rfl
  calc
    n.bits = (Nat.bit n.bodd n.div2).bits := congrArg Nat.bits (Nat.bit_bodd_div2 n).symm
    _ = n.bodd :: (n/2).bits := Nat.bits_append_bit _ _ tail

private abbrev UnarySeedChild := steinerSeedRejectionMachine
private abbrev UnarySeedSymbol := SteinerSeedWordsSymbol
private instance : Fintype UnarySeedChild.Λ := UnarySeedChild.ΛFin
private instance : Fintype UnarySeedChild.σ := UnarySeedChild.σFin

private inductive UnarySeedLabel where
  | population | loadCount | scan (side : Bool) | half (side odd : Bool)
  | sample (label : UnarySeedChild.Λ)
  deriving Fintype

private abbrev UnarySeedRegister := Option UnarySeedSymbol × UnarySeedChild.σ
private abbrev UnarySeedCode := StackMachineTag.Program (Fin 5) UnarySeedSymbol UnarySeedLabel UnarySeedRegister

private def unarySeedTrue : UnarySeedSymbol := Sum.inl true
private def unarySeedFalse : UnarySeedSymbol := Sum.inl false
private def unarySeedField : UnarySeedSymbol := Sum.inr none
private def unarySeedBit (b : Bool) : UnarySeedSymbol := Sum.inr (some b)
private def unarySeedTallies (n : ℕ) : List UnarySeedSymbol := List.replicate n unarySeedTrue
private def unarySeedInitial : UnarySeedRegister := (none,UnarySeedChild.initialState)

private def unarySeedNext (label : UnarySeedLabel) : UnarySeedCode :=
  load (fun _ => unarySeedInitial) (goto fun _ => label)
private def unarySeedPop (slot : Fin 5) (rest : UnarySeedCode) : UnarySeedCode :=
  pop slot (fun _ symbol => (symbol,UnarySeedChild.initialState)) rest

private def unarySeedSlot : Bool → Fin 5
  | false => 1
  | true => 2

private def unarySeedTag :
    StackMachineTag UnarySeedSymbol UnarySeedSymbol UnarySeedChild.Λ UnarySeedLabel UnarySeedChild.σ UnarySeedRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .sample
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def unarySeedSampleStart : UnarySeedLabel := .sample UnarySeedChild.main

private def unarySeedProgram : UnarySeedLabel → UnarySeedCode
  | .population => unarySeedPop 0 <| branch (fun r => r.1 == some unarySeedTrue)
      (unarySeedNext .loadCount) (push 0 (fun _ => unarySeedFalse) (unarySeedNext unarySeedSampleStart))
  | .loadCount => unarySeedPop 0 <| branch (fun r => r.1 == some unarySeedTrue)
      (push 1 (fun _ => unarySeedTrue) (unarySeedNext .loadCount))
      (push 0 (fun _ => unarySeedField) (unarySeedNext (.scan false)))
  | .scan side => unarySeedPop (unarySeedSlot side) <| branch (fun r => r.1.isSome)
      (unarySeedNext (.half side true))
      (push 0 (fun _ => unarySeedTrue) (unarySeedNext unarySeedSampleStart))
  | .half side odd => unarySeedPop (unarySeedSlot side) <| branch (fun r => r.1.isSome)
      (if odd then push (unarySeedSlot (!side)) (fun _ => unarySeedTrue) (unarySeedNext (.half side false))
       else unarySeedNext (.half side true))
      (push 0 (fun _ => unarySeedBit odd) (unarySeedNext (.scan (!side))))
  | .sample label => unarySeedTag.statement (UnarySeedChild.m label)

/-- Start with a unary population and the bits. Build the exact
big-endian upper limit by halving on two work tapes, then run rejection sampling. -/
abbrev steinerUnarySeedRejectionMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 0
  Γ _ := UnarySeedSymbol
  Λ := UnarySeedLabel
  main := .population
  σ := UnarySeedRegister
  initialState := unarySeedInitial
  m := unarySeedProgram

/-- The seed tape follows the unary population and its delimiter. -/
def encodeSteinerUnarySeedRejection (request : ℕ × List Bool) : List UnarySeedSymbol :=
  unarySeedTallies request.1 ++ unarySeedField :: request.2.map unarySeedBit

private def unarySeedTapes (word a b : List UnarySeedSymbol) : Fin 5 → List UnarySeedSymbol :=
  ![word,a,b,[],[]]

private def unarySeedCfg (label : Option UnarySeedLabel) (side : Bool)
    (word input half : List UnarySeedSymbol) : steinerUnarySeedRejectionMachine.Cfg :=
  ⟨label,unarySeedInitial,if side then unarySeedTapes word half input else unarySeedTapes word input half⟩

private abbrev UnarySeedRun (a b : steinerUnarySeedRejectionMachine.Cfg) (t : ℕ) :=
  EvalsToInTime steinerUnarySeedRejectionMachine.step a (some b) t

private def unarySeedOne {a b : steinerUnarySeedRejectionMachine.Cfg}
    (move : steinerUnarySeedRejectionMachine.step a = some b) : UnarySeedRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def unarySeedThen {a b c : steinerUnarySeedRejectionMachine.Cfg} {x y : ℕ}
    (first : UnarySeedRun a b x) (second : UnarySeedRun b c y) : UnarySeedRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def unarySeedRelax {a b : steinerUnarySeedRejectionMachine.Cfg} {x y : ℕ}
    (trace : UnarySeedRun a b x) (bound : x ≤ y) : UnarySeedRun a b y :=
  ⟨trace.toEvalsTo,trace.steps_le_m.trans bound⟩

private theorem unarySeedUpdate0 (word a b new : List UnarySeedSymbol) :
    Function.update (unarySeedTapes word a b) 0 new = unarySeedTapes new a b := by
  funext i
  fin_cases i <;> simp [unarySeedTapes,Function.update]

private theorem unarySeedUpdate1 (word a b new : List UnarySeedSymbol) :
    Function.update (unarySeedTapes word a b) 1 new = unarySeedTapes word new b := by
  funext i
  fin_cases i <;> simp [unarySeedTapes,Function.update]

private theorem unarySeedUpdate2 (word a b new : List UnarySeedSymbol) :
    Function.update (unarySeedTapes word a b) 2 new = unarySeedTapes word a new := by
  funext i
  fin_cases i <;> simp [unarySeedTapes,Function.update]

private def unarySeedLoad (n saved : ℕ) (bits : List UnarySeedSymbol) :
    UnarySeedRun (unarySeedCfg (some .loadCount) false (unarySeedTallies n++unarySeedField::bits) (unarySeedTallies saved) [])
      (unarySeedCfg (some (.scan false)) false (unarySeedField::bits) (unarySeedTallies (n+saved)) []) (n+1) := by
  induction n generalizing saved with
  | zero =>
    apply unarySeedOne
    simp only [FinTM2.step,steinerUnarySeedRejectionMachine,unarySeedCfg,TM2.step,TM2.stepAux,
      unarySeedProgram,unarySeedPop,unarySeedNext,Bool.false_eq_true,ite_false,unarySeedUpdate0,
      unarySeedTallies,List.replicate_zero,List.nil_append,Nat.zero_add]
    rfl
  | succ n ih =>
    have move : steinerUnarySeedRejectionMachine.step
          (unarySeedCfg (some .loadCount) false (unarySeedTrue::(unarySeedTallies n++unarySeedField::bits)) (unarySeedTallies saved) []) =
        some (unarySeedCfg (some .loadCount) false (unarySeedTallies n++unarySeedField::bits) (unarySeedTallies (saved+1)) []) := by
      simp only [FinTM2.step,steinerUnarySeedRejectionMachine,unarySeedCfg,TM2.step,TM2.stepAux,
        unarySeedProgram,unarySeedPop,unarySeedNext,Bool.false_eq_true,ite_false,unarySeedUpdate0,unarySeedUpdate1]
      rfl
    simpa only [unarySeedTallies,List.replicate_succ,List.cons_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      unarySeedThen (unarySeedOne move) (ih (saved+1))

private theorem unarySeedScanStep (side : Bool) (n : ℕ) (word : List UnarySeedSymbol) :
    steinerUnarySeedRejectionMachine.step (unarySeedCfg (some (.scan side)) side word (unarySeedTallies (n+1)) []) =
      some (unarySeedCfg (some (.half side true)) side word (unarySeedTallies n) []) := by
  cases side <;>
    simp [FinTM2.step,steinerUnarySeedRejectionMachine,unarySeedCfg,TM2.step,TM2.stepAux,unarySeedProgram,unarySeedPop,
      unarySeedNext,unarySeedSlot,unarySeedUpdate1,unarySeedUpdate2] <;> rfl

private theorem unarySeedScanDone (side : Bool) (word : List UnarySeedSymbol) :
    steinerUnarySeedRejectionMachine.step (unarySeedCfg (some (.scan side)) side word [] []) =
      some (unarySeedCfg (some unarySeedSampleStart) false (unarySeedTrue::word) [] []) := by
  cases side <;>
    simp [FinTM2.step,steinerUnarySeedRejectionMachine,unarySeedCfg,TM2.step,TM2.stepAux,unarySeedProgram,unarySeedPop,
      unarySeedNext,unarySeedSlot,unarySeedUpdate0,unarySeedUpdate1,unarySeedUpdate2] <;> rfl

private theorem unarySeedOdd (side : Bool) (n count : ℕ) (word : List UnarySeedSymbol) :
    steinerUnarySeedRejectionMachine.step
        (unarySeedCfg (some (.half side false)) side word (unarySeedTallies (n+1)) (unarySeedTallies count)) =
      some (unarySeedCfg (some (.half side true)) side word (unarySeedTallies n) (unarySeedTallies count)) := by
  cases side <;>
    simp [FinTM2.step,steinerUnarySeedRejectionMachine,unarySeedCfg,TM2.step,TM2.stepAux,unarySeedProgram,unarySeedPop,
      unarySeedNext,unarySeedSlot,unarySeedUpdate1,unarySeedUpdate2] <;> rfl

private theorem unarySeedEven (side : Bool) (n count : ℕ) (word : List UnarySeedSymbol) :
    steinerUnarySeedRejectionMachine.step
        (unarySeedCfg (some (.half side true)) side word (unarySeedTallies (n+1)) (unarySeedTallies count)) =
      some (unarySeedCfg (some (.half side false)) side word (unarySeedTallies n) (unarySeedTallies (count+1))) := by
  cases side <;>
    simp [FinTM2.step,steinerUnarySeedRejectionMachine,unarySeedCfg,TM2.step,TM2.stepAux,unarySeedProgram,unarySeedPop,
      unarySeedNext,unarySeedSlot,unarySeedUpdate1,unarySeedUpdate2] <;> rfl

private theorem unarySeedHalfDone (side odd : Bool) (count : ℕ) (word : List UnarySeedSymbol) :
    steinerUnarySeedRejectionMachine.step (unarySeedCfg (some (.half side odd)) side word [] (unarySeedTallies count)) =
      some (unarySeedCfg (some (.scan (!side))) (!side) (unarySeedBit odd::word) (unarySeedTallies count) []) := by
  cases side <;> cases odd <;>
    simp [FinTM2.step,steinerUnarySeedRejectionMachine,unarySeedCfg,TM2.step,TM2.stepAux,unarySeedProgram,unarySeedPop,
      unarySeedNext,unarySeedSlot,unarySeedUpdate0,unarySeedUpdate1,unarySeedUpdate2] <;> rfl

private def unarySeedHalve (side odd : Bool) (n count : ℕ) (word : List UnarySeedSymbol) :
    UnarySeedRun (unarySeedCfg (some (.half side odd)) side word (unarySeedTallies n) (unarySeedTallies count))
      (unarySeedCfg (some (.scan (!side))) (!side) (unarySeedBit (n+odd.toNat).bodd::word)
        (unarySeedTallies (count+(n+odd.toNat)/2)) []) (n+1) := by
  induction n generalizing odd count with
  | zero =>
    cases odd
    · exact unarySeedOne (unarySeedHalfDone side false count word)
    · exact unarySeedOne (unarySeedHalfDone side true count word)
  | succ n ih =>
    cases odd
    · have run := unarySeedThen (unarySeedOne (unarySeedOdd side n count word)) (ih true count)
      simpa only [Bool.toNat_true,Bool.toNat_false,Nat.add_zero,Nat.add_comm 1] using run
    · have run := unarySeedThen (unarySeedOne (unarySeedEven side n count word)) (ih false (count+1))
      have q : count+1+(n+false.toNat)/2 = count+(n+1+true.toNat)/2 := by simp only [Bool.toNat_true,Bool.toNat_false]; omega
      have bit : (n+1+true.toNat).bodd = (n+false.toNat).bodd := by simp only [Bool.toNat_true,Bool.toNat_false,Nat.add_zero,Nat.bodd_succ,Bool.not_not]
      rw [q] at run
      rw [bit]
      simpa only [Nat.add_comm 1] using run

private def unarySeedBitsRun (n : ℕ) (side : Bool) (word : List UnarySeedSymbol) :
    UnarySeedRun (unarySeedCfg (some (.scan side)) side word (unarySeedTallies n) [])
      (unarySeedCfg (some unarySeedSampleStart) false (unarySeedTrue::(n.bits.reverse.map unarySeedBit++word)) [] [])
      (3*n+1) := by
  cases n with
  | zero => simpa only [Nat.zero_bits,List.reverse_nil,List.map_nil,List.nil_append,unarySeedTallies,List.replicate_zero,Nat.zero_mul,Nat.mul_zero,Nat.zero_add] using unarySeedOne (unarySeedScanDone side word)
  | succ n =>
    have start := unarySeedOne (unarySeedScanStep side n word)
    have pass := unarySeedHalve side true n 0 word
    simp only [Bool.toNat_true,Nat.zero_add] at pass
    have rest := unarySeedBitsRun ((n+1)/2) (!side) (unarySeedBit (n+1).bodd::word)
    have run := unarySeedThen (unarySeedThen start pass) rest
    have bits : (n+1).bits.reverse.map unarySeedBit++word =
        ((n+1)/2).bits.reverse.map unarySeedBit++unarySeedBit (n+1).bodd::word := by
      rw [unarySeedNatBits_step (show 0 < n+1 by omega),List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
    rw [bits]
    exact unarySeedRelax run (by omega)
termination_by n
decreasing_by omega

/-- The halving loop builds the exact prepared sampler frame
from the population, keeping every tape bit in place. -/
theorem steinerUnarySeedRejectionFrame (N : ℕ) (bits : List Bool) :
    encodeSteinerSeedRejection (N,bits) =
      if 0 < N then unarySeedTrue::((N-1).bits.reverse.map unarySeedBit++unarySeedField::bits.map unarySeedBit)
      else unarySeedFalse::bits.map unarySeedBit := by
  by_cases positive : 0 < N
  · rw [encodeSteinerSeedRejection,dite_eq_left positive,ite_eq_left positive]
    change unarySeedTrue::((List.ofFn ((uniformBitsEquiv (N-1).size).symm
      (⟨N-1,Nat.lt_size_self (N-1)⟩ : Fin (2^(N-1).size)))).map unarySeedBit++unarySeedField::bits.map unarySeedBit) = _
    rw [steinerBigEndianNatBits]
  · rw [encodeSteinerSeedRejection,dite_eq_right positive,ite_eq_right positive]
    rfl

private def unarySeedPrepare (N : ℕ) (bits : List Bool) :
    UnarySeedRun (unarySeedCfg (some .population) false (encodeSteinerUnarySeedRejection (N,bits)) [] [])
      (unarySeedCfg (some unarySeedSampleStart) false (encodeSteinerSeedRejection (N,bits)) [] []) (4*N+3) := by
  cases N with
  | zero =>
    rw [steinerUnarySeedRejectionFrame,ite_eq_right (show ¬ 0 < (0 : ℕ) by omega)]
    refine unarySeedRelax (unarySeedOne ?_) (by omega)
    simp only [FinTM2.step,steinerUnarySeedRejectionMachine,unarySeedCfg,TM2.step,TM2.stepAux,encodeSteinerUnarySeedRejection,
      unarySeedProgram,unarySeedPop,unarySeedNext,Bool.false_eq_true,ite_false,unarySeedUpdate0]
    rfl
  | succ n =>
    rw [steinerUnarySeedRejectionFrame,ite_eq_left (show 0 < n+1 by omega),Nat.add_sub_cancel]
    have loadStart : steinerUnarySeedRejectionMachine.step
          (unarySeedCfg (some .population) false (encodeSteinerUnarySeedRejection (n+1,bits)) [] []) =
        some (unarySeedCfg (some .loadCount) false (unarySeedTallies n++unarySeedField::bits.map unarySeedBit) [] []) := by
      simp only [FinTM2.step,steinerUnarySeedRejectionMachine,unarySeedCfg,TM2.step,TM2.stepAux,encodeSteinerUnarySeedRejection,
        unarySeedProgram,unarySeedPop,unarySeedNext,Bool.false_eq_true,ite_false,unarySeedUpdate0]
      rfl
    have load := unarySeedLoad n 0 (bits.map unarySeedBit)
    rw [Nat.add_zero] at load
    have build := unarySeedBitsRun n false (unarySeedField::bits.map unarySeedBit)
    exact unarySeedRelax (unarySeedThen (unarySeedThen (unarySeedOne loadStart) load) build) (by omega)

private theorem unarySeedInit (word : List UnarySeedSymbol) :
    initList steinerUnarySeedRejectionMachine word = unarySeedCfg (some .population) false word [] [] := by
  apply congrArg (fun tapes : Fin 5 → List UnarySeedSymbol =>
    (⟨some .population,unarySeedInitial,tapes⟩ : steinerUnarySeedRejectionMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem unarySeedHalt (word : List UnarySeedSymbol) :
    haltList steinerUnarySeedRejectionMachine word = unarySeedCfg none false word [] [] := by
  apply congrArg (fun tapes : Fin 5 → List UnarySeedSymbol =>
    (⟨none,unarySeedInitial,tapes⟩ : steinerUnarySeedRejectionMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem unarySeedMountInit (word : List UnarySeedSymbol) :
    unarySeedTag.configuration (initList UnarySeedChild word) = unarySeedCfg (some unarySeedSampleStart) false word [] [] := by
  apply congrArg (fun tapes : Fin 5 → List UnarySeedSymbol =>
    (⟨some unarySeedSampleStart,unarySeedInitial,tapes⟩ : steinerUnarySeedRejectionMachine.Cfg))
  funext i
  fin_cases i <;> simp [unarySeedTag,initList,UnarySeedChild,steinerSeedRejectionMachine,unarySeedTapes]

private theorem unarySeedMountHalt (word : List UnarySeedSymbol) :
    unarySeedTag.configuration (haltList UnarySeedChild word) = unarySeedCfg none false word [] [] := by
  apply congrArg (fun tapes : Fin 5 → List UnarySeedSymbol =>
    (⟨none,unarySeedInitial,tapes⟩ : steinerUnarySeedRejectionMachine.Cfg))
  funext i
  fin_cases i <;> simp [unarySeedTag,haltList,UnarySeedChild,steinerSeedRejectionMachine,unarySeedTapes]

private def unarySeedSample (N : ℕ) (bits : List Bool) :
    let word := encodeSteinerSeedRejection (N,bits)
    UnarySeedRun (unarySeedCfg (some unarySeedSampleStart) false word [] [])
      (unarySeedCfg none false (steinerSeedRejectionAnswer (N,bits)) [] []) (7*word.length) := by
  dsimp only
  have child : EvalsToInTime UnarySeedChild.step (initList UnarySeedChild (encodeSteinerSeedRejection (N,bits)))
      (some (haltList UnarySeedChild (steinerSeedRejectionAnswer (N,bits)))) (7*(encodeSteinerSeedRejection (N,bits)).length) :=
    steinerSeedRejectionMachine_run (N,bits)
  have lifted := unarySeedTag.evaluation (base := UnarySeedChild.m) (host := unarySeedProgram) (fun _ => rfl) child
  change EvalsToInTime steinerUnarySeedRejectionMachine.step
    (unarySeedTag.configuration (initList UnarySeedChild (encodeSteinerSeedRejection (N,bits))))
    (some (unarySeedTag.configuration (haltList UnarySeedChild (steinerSeedRejectionAnswer (N,bits))))) _ at lifted
  rw [unarySeedMountInit,unarySeedMountHalt] at lifted
  exact lifted

private theorem unarySeedFrameFits (N : ℕ) (bits : List Bool) :
    (encodeSteinerSeedRejection (N,bits)).length ≤ (encodeSteinerUnarySeedRejection (N,bits)).length := by
  rw [steinerUnarySeedRejectionFrame]
  by_cases positive : 0 < N
  · rw [ite_eq_left positive]
    have width : (N-1).size ≤ N-1 := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [encodeSteinerUnarySeedRejection,unarySeedTallies,List.length_append,List.length_cons,List.length_map,
      List.length_replicate,List.length_reverse,Nat.size_eq_bits_len]
    omega
  · rw [ite_eq_right positive]
    simp only [encodeSteinerUnarySeedRejection,unarySeedTallies,List.length_append,List.length_cons,
      List.length_map,List.length_replicate]
    omega

/-- Compute the range's exact proposal word and then perform the same
finite-tape sampler with a bound in the original unary input length. -/
def steinerUnarySeedRejectionMachine_run (request : ℕ × List Bool) :
    let word := encodeSteinerUnarySeedRejection request
    TM2OutputsInTime steinerUnarySeedRejectionMachine word (some (steinerSeedRejectionAnswer request)) (11*word.length) := by
  obtain ⟨N,bits⟩ := request
  let input := encodeSteinerUnarySeedRejection (N,bits)
  let X := input.length
  have framed : X = N+1+bits.length := by
    simp only [X,input,encodeSteinerUnarySeedRejection,unarySeedTallies,List.length_append,List.length_cons,List.length_map,List.length_replicate]
    omega
  have fits := unarySeedFrameFits N bits
  change (encodeSteinerSeedRejection (N,bits)).length ≤ X at fits
  have all := unarySeedThen (unarySeedPrepare N bits) (unarySeedSample N bits)
  change UnarySeedRun (initList steinerUnarySeedRejectionMachine input)
    (haltList steinerUnarySeedRejectionMachine (steinerSeedRejectionAnswer (N,bits))) (11*X)
  rw [unarySeedInit,unarySeedHalt]
  exact unarySeedRelax all (by omega)

/-- The full unary-range sampler is linear in the population frame and tape. -/
noncomputable def steinerUnarySeedRejectionMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnarySeedRejection id steinerSeedRejectionAnswer where
  tm := steinerUnarySeedRejectionMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 11*Polynomial.X
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerUnarySeedRejectionMachine_run request

end OnlineReachabilityPreservers
