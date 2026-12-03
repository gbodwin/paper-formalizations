import DirectedFlowCutGap.BinaryRejectionAttempt

/-! The recorded fee of bounded rejection stays within the same interval
bound on both complete runs and tape exhaustion. -/
namespace DirectedFlowCutGap.BinaryRejectionAttempt

open BinaryArithmetic BinaryCounters
open BinarySamplerCost (instructionBound width_bits_length width_value_le predecessor_length)

private theorem word_cap (bound tape : Bits) :
    (BinaryRandomWordAttempt.run (sizeBits bound).1 tape).steps ≤ 64 * (bound.length + 2)^2 := by
  apply (BinaryRandomWordAttempt.run_paid (sizeBits bound).1 tape).trans
  unfold BinaryRandomWord.instructionBound
  have count := width_value_le bound
  have size := width_bits_length bound
  have countFits : value (sizeBits bound).1 + 1 ≤ bound.length + 2 := by omega
  have sizeFits : (sizeBits bound).1.length + 1 ≤ bound.length + 2 := by omega
  calc
    _ ≤ 64 * (bound.length + 2) * (bound.length + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 64 countFits) sizeFits
    _ = _ := by ring

private theorem step_cap (T B F z w x c p i a : ℕ)
    (zero : z ≤ 4 * (F + 1)) (width : w ≤ 32 * (B + 1)^2) (word : x ≤ 64 * (B + 2)^2)
    (compare : c ≤ 16 * (B + 1)) (previous : p ≤ 32 * (F + 1))
    (increment : i ≤ 8 * T) (add : a ≤ 16 * (T + B + 1)) :
    z + w + x + c + p + i + a + 24 ≤ 2048 * (T + B + F + 2)^2 := by
  have linear := Nat.le_self_pow (by decide : 2 ≠ 0) (T + B + F + 2)
  have light : (B + 1)^2 ≤ (T + B + F + 2)^2 := Nat.pow_le_pow_left (by omega) 2
  have wide : (B + 2)^2 ≤ (T + B + F + 2)^2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

set_option maxHeartbeats 1200000 in
theorem run_limits (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits) :
    let result := run bound positive fuel tape
    (∀ item ∈ result.sample, item.trials.length ≤ value fuel ∧
      item.consumed.length ≤ value fuel + bound.length + 1) ∧
    result.steps ≤ instructionBound bound fuel := by
  generalize numeric : value fuel = trials
  induction trials using Nat.strong_induction_on generalizing fuel tape with
  | h trials earlier =>
    let width := sizeBits bound
    let word := BinaryRandomWordAttempt.run width.1 tape
    let unit := 2048 * (value fuel + bound.length + fuel.length + 2)^2
    have total : instructionBound bound fuel = (value fuel + 1) * unit := by
      unfold instructionBound unit
      ring
    have unitFits : unit ≤ instructionBound bound fuel := by
      rw [total]
      exact Nat.le_mul_of_pos_left unit (by omega)
    have zeroPaid := (isZero_spec fuel).2
    have widthPaid := (sizeBits_spec bound).2
    have wordPaid := word_cap bound tape
    rw [run]
    dsimp only
    split
    · refine ⟨?_,?_⟩
      · intro item member
        obtain rfl := Option.mem_some_iff.mp member
        simp
      · apply le_trans _ unitFits
        have ceiling := step_cap (value fuel) bound.length fuel.length (isZero fuel).2 0 0 0 0 0 0
          zeroPaid (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        change (isZero fuel).2 + 8 ≤ _
        exact (Nat.add_le_add_left (by decide : 8 ≤ 24) _).trans ceiling
    next running =>
      have hasTrial : 0 < value fuel := Nat.pos_of_ne_zero fun absent =>
        running ((isZero_spec fuel).1.mpr absent)
      split
      · refine ⟨by simp,?_⟩
        apply le_trans _ unitFits
        have ceiling := step_cap (value fuel) bound.length fuel.length
          (isZero fuel).2 width.2 word.steps 0 0 0 0 zeroPaid widthPaid wordPaid
          (by omega) (by omega) (by omega) (by omega)
        change (isZero fuel).2 + width.2 + word.steps + 8 ≤ unit
        exact (Nat.add_le_add_left (by decide : 8 ≤ 24) _).trans ceiling
      next bits present =>
        let order := BinaryArithmetic.compare bits bound
        have wordLength := BinaryRandomWordAttempt.run_bits_length width.1 tape bits present
        have sameWidth : max bits.length bound.length = bound.length :=
          max_eq_right (wordLength.le.trans (width_value_le bound))
        have orderPaid : order.steps ≤ 16 * (bound.length + 1) := by
          simpa only [order,sameWidth] using (compare_spec bits bound).2.2
        split
        · refine ⟨?_,?_⟩
          · intro item member
            obtain rfl := Option.mem_some_iff.mp member
            refine ⟨?_, (width_bits_length bound).trans (by omega)⟩
            change 1 ≤ trials
            omega
          · apply le_trans _ unitFits
            have ceiling := step_cap (value fuel) bound.length fuel.length
              (isZero fuel).2 width.2 word.steps order.steps 0 0 0 zeroPaid widthPaid wordPaid orderPaid
              (by omega) (by omega) (by omega)
            change (isZero fuel).2 + width.2 + word.steps + order.steps + 16 ≤ unit
            exact (Nat.add_le_add_left (by decide : 16 ≤ 24) _).trans ceiling
        · let previous := predecessor fuel
          let tail := run bound positive previous.1 word.rest
          have valuePrevious : value previous.1 + 1 = value fuel := by
            rw [(predecessor_spec fuel).1]
            omega
          have less : value previous.1 < trials := by omega
          have facts := earlier (value previous.1) less previous.1 word.rest rfl
          have tailPaid : tail.steps ≤ value fuel * unit := by
            apply facts.2.trans
            unfold instructionBound unit
            calc
              _ = value fuel * (2048 * (value previous.1 + bound.length + previous.1.length + 2)^2) := by
                rw [valuePrevious]
                ring
              _ ≤ _ := by
                have narrower := predecessor_length fuel
                gcongr
                omega
          have previousPaid := (predecessor_spec fuel).2.2
          split
          · refine ⟨by simp,?_⟩
            have ceiling := step_cap (value fuel) bound.length fuel.length
              (isZero fuel).2 width.2 word.steps order.steps previous.2 0 0 zeroPaid widthPaid wordPaid orderPaid
              previousPaid (by omega) (by omega)
            change (isZero fuel).2 + width.2 + word.steps + order.steps + previous.2 + tail.steps + 12 ≤ _
            rw [total,Nat.add_mul,Nat.one_mul]
            change (isZero fuel).2 + width.2 + word.steps + order.steps + previous.2 + 24 ≤ unit at ceiling
            omega
          next returned someTail =>
            obtain ⟨trialsWidth,readWidth⟩ := facts.1 returned (by simpa only [someTail,Option.mem_some_iff])
            let inc := increment true returned.trials
            let collect := add false width.1 returned.consumed
            have incWidth : inc.1.length ≤ value fuel := by
              have expanded := (increment_spec true returned.trials).2.1
              change inc.1.length ≤ returned.trials.length + 1 at expanded
              omega
            have readMax : max width.1.length returned.consumed.length ≤ value fuel + bound.length := by
              exact max_le ((width_bits_length bound).trans (by omega)) (by omega)
            have collectWidth : collect.1.length ≤ value fuel + bound.length + 1 :=
              (add_spec false width.1 returned.consumed).2.1.trans (by omega)
            have incPaid : inc.2 ≤ 8 * value fuel :=
              (increment_spec true returned.trials).2.2.trans (Nat.mul_le_mul_left 8 (by omega))
            have collectPaid : collect.2 ≤ 16 * (value fuel + bound.length + 1) :=
              (add_spec false width.1 returned.consumed).2.2.trans
                (Nat.mul_le_mul_left 16 (Nat.add_le_add_right readMax 1))
            have returnedFee : returned.steps = tail.steps :=
              (sample_steps bound positive previous.1 word.rest someTail).symm
            have ceiling := step_cap (value fuel) bound.length fuel.length
              (isZero fuel).2 width.2 word.steps order.steps previous.2 inc.2 collect.2 zeroPaid widthPaid
              wordPaid orderPaid previousPaid incPaid collectPaid
            refine ⟨?_,?_⟩
            · intro item member
              obtain rfl := Option.mem_some_iff.mp member
              change inc.1.length ≤ trials ∧ collect.1.length ≤ trials + bound.length + 1
              rw [← numeric]
              exact ⟨incWidth,collectWidth⟩
            · change (isZero fuel).2 + width.2 + word.steps + order.steps + previous.2 + returned.steps +
                inc.2 + collect.2 + 24 ≤ instructionBound bound fuel
              rw [returnedFee,total,Nat.add_mul,Nat.one_mul]
              change _ ≤ unit at ceiling
              omega

theorem run_paid (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits) :
    (run bound positive fuel tape).steps ≤ instructionBound bound fuel :=
  (run_limits bound positive fuel tape).2

def tapeBudget (T B F : ℕ) : ℕ :=
  (T+1)*(2048*(T+B+F+2)^2)

private theorem full_word_uses_tape (bound : Bits) (positive : 0 < value bound)
    (tape bits : Bits) (found : (BinaryRandomWordAttempt.run (sizeBits bound).1 tape).bits = some bits) :
    (BinaryRandomWordAttempt.run (sizeBits bound).1 tape).rest.length < tape.length := by
  let count := (sizeBits bound).1
  have nonzero : 0 < value count := by
    change 0 < value (sizeBits bound).1
    rw [(sizeBits_spec bound).1]
    exact Nat.size_pos.mpr positive
  have present : 0 < tape.length := by
    cases tape with
    | nil =>
      have notZero : (isZero count).1 ≠ true :=
        fun zero => (Nat.ne_of_gt nonzero) ((isZero_spec count).1.mp zero)
      change (BinaryRandomWordAttempt.run count []).bits = some bits at found
      simp [BinaryRandomWordAttempt.run,notZero] at found
    | cons bit rest => simp
  obtain ⟨used,rest⟩ := BinaryRandomWordAttempt.run_trace count tape
  change (BinaryRandomWordAttempt.run count tape).rest.length < _
  rw [rest,List.length_drop,used]
  omega

set_option maxHeartbeats 1200000 in
theorem run_tape_limits (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits) :
    let result := run bound positive fuel tape
    (∀ item ∈ result.sample, item.trials.length ≤ tape.length ∧
      item.consumed.length ≤ tape.length+bound.length+1) ∧
    result.steps ≤ tapeBudget tape.length bound.length fuel.length := by
  generalize length : tape.length = T
  induction T using Nat.strong_induction_on generalizing fuel tape with
  | h T earlier =>
    rw [← length]
    let width := sizeBits bound
    let word := BinaryRandomWordAttempt.run width.1 tape
    let unit := 2048*(tape.length+bound.length+fuel.length+2)^2
    have total : tapeBudget tape.length bound.length fuel.length = (tape.length+1)*unit := rfl
    have unitFits : unit ≤ tapeBudget tape.length bound.length fuel.length := by
      rw [total]
      exact Nat.le_mul_of_pos_left unit (by omega)
    have zeroPaid := (isZero_spec fuel).2
    have widthPaid := (sizeBits_spec bound).2
    have wordPaid := word_cap bound tape
    rw [run]
    dsimp only
    split
    · refine ⟨?_,?_⟩
      · intro item member
        obtain rfl := Option.mem_some_iff.mp member
        simp
      · apply le_trans _ unitFits
        have ceiling := step_cap tape.length bound.length fuel.length (isZero fuel).2 0 0 0 0 0 0
          zeroPaid (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        change (isZero fuel).2+8 ≤ _
        exact (Nat.add_le_add_left (by decide : 8 ≤ 24) _).trans ceiling
    · split
      · refine ⟨by simp,?_⟩
        apply le_trans _ unitFits
        have ceiling := step_cap tape.length bound.length fuel.length
          (isZero fuel).2 width.2 word.steps 0 0 0 0 zeroPaid widthPaid wordPaid
          (by omega) (by omega) (by omega) (by omega)
        change (isZero fuel).2+width.2+word.steps+8 ≤ unit
        exact (Nat.add_le_add_left (by decide : 8 ≤ 24) _).trans ceiling
      next bits present =>
        let order := BinaryArithmetic.compare bits bound
        have wordLength := BinaryRandomWordAttempt.run_bits_length width.1 tape bits present
        have compareWidth : max bits.length bound.length = bound.length :=
          max_eq_right (wordLength.le.trans (width_value_le bound))
        have orderPaid : order.steps ≤ 16*(bound.length+1) := by
          simpa only [order,compareWidth] using (compare_spec bits bound).2.2
        have shorter : word.rest.length < tape.length := full_word_uses_tape bound positive tape bits present
        split
        · refine ⟨?_,?_⟩
          · intro item member
            obtain rfl := Option.mem_some_iff.mp member
            refine ⟨?_, (width_bits_length bound).trans (by omega)⟩
            change 1 ≤ tape.length
            omega
          · apply le_trans _ unitFits
            have ceiling := step_cap tape.length bound.length fuel.length
              (isZero fuel).2 width.2 word.steps order.steps 0 0 0 zeroPaid widthPaid wordPaid orderPaid
              (by omega) (by omega) (by omega)
            change (isZero fuel).2+width.2+word.steps+order.steps+16 ≤ unit
            exact (Nat.add_le_add_left (by decide : 16 ≤ 24) _).trans ceiling
        · let previous := predecessor fuel
          let tail := run bound positive previous.1 word.rest
          have less : word.rest.length < T := shorter.trans_eq length
          have facts := earlier word.rest.length less previous.1 word.rest rfl
          have tailPaid : tail.steps ≤ tape.length*unit := by
            apply facts.2.trans
            unfold tapeBudget unit
            have fewer : word.rest.length+1 ≤ tape.length := shorter
            have narrower := predecessor_length fuel
            gcongr
          have previousPaid := (predecessor_spec fuel).2.2
          split
          · refine ⟨by simp,?_⟩
            have ceiling := step_cap tape.length bound.length fuel.length
              (isZero fuel).2 width.2 word.steps order.steps previous.2 0 0 zeroPaid widthPaid wordPaid orderPaid
              previousPaid (by omega) (by omega)
            change (isZero fuel).2+width.2+word.steps+order.steps+previous.2+tail.steps+12 ≤ _
            rw [total,Nat.add_mul,Nat.one_mul]
            change (isZero fuel).2+width.2+word.steps+order.steps+previous.2+24 ≤ unit at ceiling
            omega
          next returned someTail =>
            obtain ⟨trialsWidth,readWidth⟩ := facts.1 returned (by simpa only [someTail,Option.mem_some_iff])
            let inc := increment true returned.trials
            let collect := add false width.1 returned.consumed
            have incWidth : inc.1.length ≤ tape.length :=
              (increment_spec true returned.trials).2.1.trans (by omega)
            have readMax : max width.1.length returned.consumed.length ≤ tape.length+bound.length :=
              max_le ((width_bits_length bound).trans (by omega)) (by omega)
            have collectWidth : collect.1.length ≤ tape.length+bound.length+1 :=
              (add_spec false width.1 returned.consumed).2.1.trans (by omega)
            have incPaid : inc.2 ≤ 8*tape.length :=
              (increment_spec true returned.trials).2.2.trans (Nat.mul_le_mul_left 8 (by omega))
            have collectPaid : collect.2 ≤ 16*(tape.length+bound.length+1) :=
              (add_spec false width.1 returned.consumed).2.2.trans
                (Nat.mul_le_mul_left 16 (Nat.add_le_add_right readMax 1))
            have returnedFee : returned.steps = tail.steps :=
              (sample_steps bound positive previous.1 word.rest someTail).symm
            have ceiling := step_cap tape.length bound.length fuel.length
              (isZero fuel).2 width.2 word.steps order.steps previous.2 inc.2 collect.2 zeroPaid widthPaid
              wordPaid orderPaid previousPaid incPaid collectPaid
            refine ⟨?_,?_⟩
            · intro item member
              obtain rfl := Option.mem_some_iff.mp member
              exact ⟨incWidth,collectWidth⟩
            · change (isZero fuel).2+width.2+word.steps+order.steps+previous.2+returned.steps+
                inc.2+collect.2+24 ≤ tapeBudget tape.length bound.length fuel.length
              rw [returnedFee,total,Nat.add_mul,Nat.one_mul]
              change _ ≤ unit at ceiling
              omega

theorem run_paid_by_tape (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits) :
    (run bound positive fuel tape).steps ≤ tapeBudget tape.length bound.length fuel.length :=
  (run_tape_limits bound positive fuel tape).2

end DirectedFlowCutGap.BinaryRejectionAttempt
