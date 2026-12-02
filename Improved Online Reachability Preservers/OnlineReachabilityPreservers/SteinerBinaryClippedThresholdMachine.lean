import OnlineReachabilityPreservers.SteinerBinaryToUnaryMachine

/-! Decode an arbitrary binary cutoff without exceeding the unary vertex bound. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private inductive ClipThresholdStage where
  | reverse | digit | double | restore
  deriving DecidableEq

private instance : Fintype ClipThresholdStage where
  elems := {.reverse,.digit,.double,.restore}
  complete := by intro label; cases label <;> simp

private abbrev ClipThresholdStmt := TM2.Stmt (fun _ : Fin 5 => Bool) ClipThresholdStage (Option Bool)

private def thresholdNext (phase : ClipThresholdStage) : ClipThresholdStmt :=
  load (fun _ => none) (goto fun _ => phase)

private def thresholdObserve (_ bit : Option Bool) := bit

/-- Use one capacity token if available, so the next accumulator never exceeds the bound. -/
private def thresholdAddTally (next : ClipThresholdStmt) : ClipThresholdStmt :=
  pop 4 thresholdObserve <| branch Option.isSome (push 3 (fun _ => true) next) next

private def thresholdProgram : ClipThresholdStage → ClipThresholdStmt
  | .reverse =>
      pop 0 thresholdObserve <| branch Option.isSome
        (push 1 (·.getD false) (thresholdNext .reverse)) (thresholdNext .digit)
  | .digit =>
      pop 1 thresholdObserve <| branch Option.isSome
        (branch (·.getD false) (thresholdAddTally (thresholdNext .double)) (thresholdNext .double))
        (load (fun _ => none) halt)
  | .double =>
      pop 2 thresholdObserve <| branch Option.isSome
        (thresholdAddTally (thresholdAddTally (thresholdNext .double))) (thresholdNext .restore)
  | .restore =>
      pop 3 thresholdObserve <| branch Option.isSome
        (push 2 (fun _ => true) (push 4 (fun _ => true) (thresholdNext .restore))) (thresholdNext .digit)

/-- Port 0 takes low-first bits and port 4 the unary cap. The result is on port 2. -/
abbrev steinerBinaryClippedThresholdMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := ClipThresholdStage
  σ := Option Bool
  main := .reverse
  initialState := none
  m := thresholdProgram

private abbrev ThresholdHost := steinerBinaryClippedThresholdMachine

private def thresholdConfig (phase : Option ClipThresholdStage) (low high : List Bool)
    (accumulator next available : ℕ) : ThresholdHost.Cfg :=
  ⟨phase,none,![low,high,List.replicate accumulator true,List.replicate next true,List.replicate available true]⟩

/-- The cutoff and its unary bound arrive on separate tapes. -/
def steinerBinaryClippedThresholdStart (bits : List Bool) (cap : ℕ) : ThresholdHost.Cfg :=
  thresholdConfig (some .reverse) bits [] 0 0 cap

/-- The bounded value and the full restored cap occupy separate output tapes. -/
def steinerBinaryClippedThresholdHalted (value cap : ℕ) : ThresholdHost.Cfg :=
  thresholdConfig none [] [] value 0 cap

private abbrev ThresholdRun (start finish : ThresholdHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThresholdHost.step start (some finish) time

private def thresholdThen {first middle last : ThresholdHost.Cfg} {x y : ℕ}
    (before : ThresholdRun first middle x) (after : ThresholdRun middle last y) : ThresholdRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thresholdOne {first last : ThresholdHost.Cfg}
    (step : ThresholdHost.step first = some last) : ThresholdRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private theorem threshold_set0 (a b c d e word : List Bool) :
    Function.update (![a,b,c,d,e] : Fin 5 → List Bool) 0 word = ![word,b,c,d,e] := by
  funext i
  fin_cases i <;> simp [Function.update]

private theorem threshold_set1 (a b c d e word : List Bool) :
    Function.update (![a,b,c,d,e] : Fin 5 → List Bool) 1 word = ![a,word,c,d,e] := by
  funext i
  fin_cases i <;> simp [Function.update]

private theorem threshold_set2 (a b c d e word : List Bool) :
    Function.update (![a,b,c,d,e] : Fin 5 → List Bool) 2 word = ![a,b,word,d,e] := by
  funext i
  fin_cases i <;> simp [Function.update]

private theorem threshold_set3 (a b c d e word : List Bool) :
    Function.update (![a,b,c,d,e] : Fin 5 → List Bool) 3 word = ![a,b,c,word,e] := by
  funext i
  fin_cases i <;> simp [Function.update]

private theorem threshold_set4 (a b c d e word : List Bool) :
    Function.update (![a,b,c,d,e] : Fin 5 → List Bool) 4 word = ![a,b,c,d,word] := by
  funext i
  fin_cases i <;> simp [Function.update]

private def thresholdReverse (input moved : List Bool) (cap : ℕ) :
    ThresholdRun (thresholdConfig (some .reverse) input moved 0 0 cap)
      (thresholdConfig (some .digit) [] (input.reverse++moved) 0 0 cap) (input.length+1) := by
  induction input generalizing moved with
  | nil =>
    apply thresholdOne
    simp [FinTM2.step,thresholdConfig,TM2.step,TM2.stepAux,thresholdProgram,thresholdObserve,
      thresholdNext,threshold_set0,threshold_set1]
    rfl
  | cons bit bits ih =>
    have first : ThresholdRun (thresholdConfig (some .reverse) (bit::bits) moved 0 0 cap)
        (thresholdConfig (some .reverse) bits (bit::moved) 0 0 cap) 1 := by
      apply thresholdOne
      simp [FinTM2.step,thresholdConfig,TM2.step,TM2.stepAux,thresholdProgram,thresholdObserve,
        thresholdNext,threshold_set0,threshold_set1]
      rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm,
      Nat.add_assoc] using thresholdThen first (ih (bit::moved))

private def thresholdBit (bit : Bool) : ℕ := if bit then 1 else 0

private def thresholdRead (bit : Bool) (bits : List Bool) (value cap : ℕ) :
    ThresholdRun (thresholdConfig (some .digit) [] (bit::bits) value 0 cap)
      (thresholdConfig (some .double) [] bits value (min (thresholdBit bit) cap) (cap-thresholdBit bit)) 1 := by
  apply thresholdOne
  cases bit with
  | false =>
    simp only [thresholdBit,Bool.false_eq_true,ite_false,Nat.zero_min,Nat.sub_zero]
    simp [FinTM2.step,thresholdConfig,TM2.step,TM2.stepAux,thresholdProgram,thresholdObserve,
      thresholdNext,thresholdAddTally,threshold_set1,threshold_set3,threshold_set4]
    rfl
  | true =>
    cases cap with
    | zero =>
      simp only [thresholdBit,ite_true,Nat.min_zero,Nat.zero_sub]
      simp [FinTM2.step,thresholdConfig,TM2.step,TM2.stepAux,thresholdProgram,thresholdObserve,
        thresholdNext,thresholdAddTally,threshold_set1,threshold_set3,threshold_set4]
      rfl
    | succ cap =>
      simp only [thresholdBit,ite_true,Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le cap)),Nat.succ_sub_one]
      simp [FinTM2.step,thresholdConfig,TM2.step,TM2.stepAux,thresholdProgram,thresholdObserve,
        thresholdNext,thresholdAddTally,List.replicate_succ,threshold_set1,threshold_set3,threshold_set4]
      rfl

private def thresholdDoubleStep (bits : List Bool) (value next available : ℕ) :
    ThresholdRun (thresholdConfig (some .double) [] bits (value+1) next available)
      (thresholdConfig (some .double) [] bits value (next+min 2 available) (available-2)) 1 := by
  apply thresholdOne
  rcases available with _ | _ | available
  · simp only [Nat.min_zero,Nat.add_zero,Nat.zero_sub]
    simp [FinTM2.step,thresholdConfig,TM2.step,TM2.stepAux,thresholdProgram,thresholdObserve,
      thresholdNext,thresholdAddTally,List.replicate_succ,threshold_set2,threshold_set3,threshold_set4]
    rfl
  ·
    simp [FinTM2.step,thresholdConfig,TM2.step,TM2.stepAux,thresholdProgram,thresholdObserve,
      thresholdNext,thresholdAddTally,List.replicate_succ,threshold_set2,threshold_set3,threshold_set4]
    rfl
  · have enough : 2 ≤ available+2 := by omega
    simp only [Nat.min_eq_left enough]
    simp [FinTM2.step,thresholdConfig,TM2.step,TM2.stepAux,thresholdProgram,thresholdObserve,
      thresholdNext,thresholdAddTally,List.replicate_succ,threshold_set2,threshold_set3,threshold_set4]
    rfl

private def thresholdDouble (bits : List Bool) (value next available : ℕ) :
    ThresholdRun (thresholdConfig (some .double) [] bits value next available)
      (thresholdConfig (some .restore) [] bits 0 (next+min (2*value) available) (available-2*value)) (value+1) := by
  induction value generalizing next available with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_min,Nat.add_zero,Nat.sub_zero]
    apply thresholdOne
    simp [FinTM2.step,thresholdConfig,TM2.step,TM2.stepAux,thresholdProgram,thresholdObserve,
      thresholdNext,thresholdAddTally,threshold_set2,threshold_set3,threshold_set4]
    rfl
  | succ value ih =>
    have add : next+min 2 available+min (2*value) (available-2) = next+min (2*(value+1)) available := by omega
    have left : available-2-2*value = available-2*(value+1) := by omega
    have ticks : 1+(value+1) = value+1+1 := by omega
    simpa only [ticks,add,left] using
      thresholdThen (thresholdDoubleStep bits value next available) (ih (next+min 2 available) (available-2))

private def thresholdRestore (bits : List Bool) (value next available : ℕ) :
    ThresholdRun (thresholdConfig (some .restore) [] bits value next available)
      (thresholdConfig (some .digit) [] bits (value+next) 0 (available+next)) (next+1) := by
  induction next generalizing value available with
  | zero =>
    simp only [Nat.add_zero]
    apply thresholdOne
    simp [FinTM2.step,thresholdConfig,TM2.step,TM2.stepAux,thresholdProgram,thresholdObserve,
      thresholdNext,threshold_set2,threshold_set3,threshold_set4]
    rfl
  | succ next ih =>
    have first : ThresholdRun (thresholdConfig (some .restore) [] bits value (next+1) available)
        (thresholdConfig (some .restore) [] bits (value+1) next (available+1)) 1 := by
      apply thresholdOne
      simp [FinTM2.step,thresholdConfig,TM2.step,TM2.stepAux,thresholdProgram,thresholdObserve,
        thresholdNext,List.replicate_succ,threshold_set2,threshold_set3,threshold_set4]
      rfl
    have accum : value+1+next = value+(next+1) := by omega
    have cap : available+1+next = available+(next+1) := by omega
    have ticks : 1+(next+1) = next+1+1 := by omega
    simpa only [accum,cap,ticks] using thresholdThen first (ih (value+1) (available+1))

private def thresholdUpdate (cap value : ℕ) (bit : Bool) : ℕ :=
  min cap (2*value+thresholdBit bit)

private def thresholdDigit (bits : List Bool) (value cap : ℕ) (bit : Bool) :
    let next := thresholdUpdate cap value bit
    ThresholdRun (thresholdConfig (some .digit) [] (bit::bits) value 0 cap)
      (thresholdConfig (some .digit) [] bits next 0 cap) (value+next+3) := by
  intro next
  let one := thresholdBit bit
  let first := thresholdRead bit bits value cap
  let second := thresholdDouble bits value (min one cap) (cap-one)
  have cells : min one cap+min (2*value) (cap-one) = next := by
    change _ = min cap (2*value+one)
    omega
  have replenished : cap-one-2*value+next=cap := by
    change cap-one-2*value+min cap (2*value+one)=cap
    omega
  have restored := thresholdRestore bits 0 next (cap-one-2*value)
  rw [Nat.zero_add,replenished] at restored
  change ThresholdRun _ (thresholdConfig (some .restore) [] bits 0 (min one cap+min (2*value) (cap-one))
      (cap-one-2*value)) _ at second
  rw [cells] at second
  have ticks : 1+(value+1)+(next+1) = value+next+3 := by omega
  simpa only [ticks] using thresholdThen (thresholdThen first second) restored


private def thresholdLoop (high : List Bool) (value cap : ℕ) (safe : value≤cap) :
    ThresholdRun (thresholdConfig (some .digit) [] high value 0 cap)
      (steinerBinaryClippedThresholdHalted (high.foldl (thresholdUpdate cap) value) cap)
      ((2*cap+3)*high.length+1) := by
  induction high generalizing value with
  | nil =>
    apply thresholdOne
    simp only [List.foldl_nil,steinerBinaryClippedThresholdHalted]
    simp [FinTM2.step,thresholdConfig,TM2.step,TM2.stepAux,thresholdProgram,thresholdObserve,
      thresholdNext,thresholdAddTally,threshold_set1,threshold_set3,threshold_set4]
    rfl
  | cons bit bits ih =>
    let next := thresholdUpdate cap value bit
    have fits : next≤cap := Nat.min_le_left _ _
    have step := thresholdDigit bits value cap bit
    have rest := ih next fits
    let joined := thresholdThen step rest
    refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
    simp only [List.length_cons,Nat.mul_succ]
    omega

private theorem thresholdUpdate_clipped (cap value : ℕ) (bit : Bool) :
    thresholdUpdate cap (min cap value) bit = min cap (2*value+thresholdBit bit) := by
  by_cases fits : value≤cap
  · rw [Nat.min_eq_right fits]
    rfl
  · have saturated : cap≤value := by omega
    unfold thresholdUpdate
    rw [Nat.min_eq_left saturated]
    have first : cap ≤ 2*cap+thresholdBit bit := by omega
    have second : cap ≤ 2*value+thresholdBit bit := by omega
    rw [Nat.min_eq_left first,Nat.min_eq_left second]

private theorem thresholdFold_reverse (cap : ℕ) (bits : List Bool) :
    bits.reverse.foldl (thresholdUpdate cap) 0 = min cap (binaryWordValue bits) := by
  induction bits with
  | nil => simp [binaryWordValue]
  | cons bit bits ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    change thresholdUpdate cap (min cap (binaryWordValue bits)) bit = _
    rw [thresholdUpdate_clipped]
    congr 1
    cases bit
    · change 2*binaryWordValue bits+0 = 0+2*binaryWordValue bits
      omega
    · change 2*binaryWordValue bits+1 = 1+2*binaryWordValue bits
      omega

/-- Decode any low-first word, including leading zero padding. The accumulator
is bounded by the unary cap at every digit, and the cap tape is restored intact. -/
def steinerBinaryClippedThresholdMachine_run (bits : List Bool) (cap : ℕ) :
    ThresholdRun (steinerBinaryClippedThresholdStart bits cap)
      (steinerBinaryClippedThresholdHalted (min cap (binaryWordValue bits)) cap)
      ((2*cap+4)*bits.length+2) := by
  have reversed := thresholdReverse bits [] cap
  simp only [List.append_nil] at reversed
  have loop := thresholdLoop bits.reverse 0 cap (Nat.zero_le _)
  rw [thresholdFold_reverse,List.length_reverse] at loop
  have joined := thresholdThen reversed loop
  have time : bits.length+1+((2*cap+3)*bits.length+1) = (2*cap+4)*bits.length+2 := by
    simp only [Nat.add_mul]
    omega
  simpa only [steinerBinaryClippedThresholdStart,time] using joined

/-- Cap zero performs no unary accumulation, and even arbitrarily wide cutoff words
have a bound polynomial in the vertex count and bit width. -/
theorem steinerBinaryClippedThreshold_time_le (bits : List Bool) (cap : ℕ) :
    (2*cap+4)*bits.length+2 ≤ (2*(cap+bits.length)+4)*(cap+bits.length)+2 := by
  have capFit : cap≤cap+bits.length := Nat.le_add_right _ _
  have widthFit : bits.length≤cap+bits.length := Nat.le_add_left _ _
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) widthFit) _

end OnlineReachabilityPreservers
