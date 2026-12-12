import DirectedFlowCutGap.BinaryFamilyAccess

/-! The physical width of the returned key matters even when it has high zero bits. -/
namespace DirectedFlowCutGap.RejectionIndexWidth
open BinaryArithmetic BinaryCounters BinaryRejectionAttempt

theorem index_length (bound : Bits) (positive : 0 < value bound) (fuel tape : Bits)
    {r : BinaryBoundedSampler.Output bound} (found : (run bound positive fuel tape).sample = some r) :
    r.index.length ≤ (value bound).size := by
  generalize hv : value fuel = trials
  induction trials using Nat.strong_induction_on generalizing fuel tape r with
  | h trials earlier =>
    rw [run] at found
    dsimp only at found
    split at found
    · cases found
      exact Nat.zero_le _
    next running =>
      split at found
      · contradiction
      next bits success =>
        split at found
        · cases found
          exact (BinaryRandomWordAttempt.run_bits_length _ _ bits success).le.trans_eq
            (sizeBits_spec bound).1
        · have available : 0 < value fuel := Nat.pos_of_ne_zero fun vanished =>
            running ((isZero_spec fuel).1.mpr vanished)
          have smaller : value (predecessor fuel).1 < trials := by
            rw [(predecessor_spec fuel).1]
            omega
          split at found
          · contradiction
          next raw on =>
            cases found
            have tail := earlier _ smaller _ _ (r := raw) on rfl
            exact tail

end DirectedFlowCutGap.RejectionIndexWidth
