import DirectedFlowCutGap.AddressedIntegerCutoff

/-! The first dimension where the exact integer cutoff can select its hard
branch. The numerical gate can be checked without allocating a dense graph. -/
namespace DirectedFlowCutGap.BinaryIntegerCutoff

open IntegerEpochParameters

private theorem restart_le_of_lt {n k : ℕ} (room : n+2 < 2^k) :
    restart n ≤ k+1 := by
  have log : Nat.log 2 (n+2) < k := Nat.log_lt_of_lt_pow (by omega) room
  rw [restart,Nat.log2_eq_log_two]
  omega

theorem hardDimension_lower {n : ℕ} (gate : 64*cap n ≤ n) : (2 : ℕ)^86 ≤ n := by
  by_contra below
  have hn : n < (2 : ℕ)^86 := lt_of_not_ge below
  let f := fuel n
  have lower : (2 : ℕ)^(6+2*f) ≤ n := by
    rw [pow_add,pow_mul]
    exact gate
  have small := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (lower.trans_lt hn)
  have fmax : f ≤ 39 := by omega
  have cubic : n^3 < restart n ^ f := cubic_lt_restart_power n
  by_cases room : n+2 < (2 : ℕ)^86
  · have restart87 : restart n ≤ 87 := restart_le_of_lt room
    have lower27 : (2 : ℕ)^((6+2*f)*27) ≤ n^27 := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left lower _
    have upper27 : n^27 < (2 : ℕ)^(58*f) := calc
      n^27 = (n^3)^9 := by rw [← pow_mul]
      _ < (restart n ^ f)^9 := Nat.pow_lt_pow_left cubic (by decide)
      _ = (restart n ^ 9)^f := by rw [← pow_mul,← pow_mul,Nat.mul_comm f 9]
      _ ≤ ((2 : ℕ)^58)^f := Nat.pow_le_pow_left
        ((Nat.pow_le_pow_left restart87 9).trans (by decide)) f
      _ = (2 : ℕ)^(58*f) := (pow_mul ..).symm
    have exp := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (lower27.trans_lt upper27)
    omega
  · have restart88 : restart n ≤ 88 := restart_le_of_lt
      ((Nat.add_le_add_right hn.le 2).trans_lt (by decide : (2 : ℕ)^86+2 < 2^87))
    have atLeast : (2 : ℕ)^86-2 ≤ n := by omega
    have lower3 : 88^39 ≤ n^3 :=
      (by decide : (88 : ℕ)^39 ≤ ((2 : ℕ)^86-2)^3).trans (Nat.pow_le_pow_left atLeast _)
    have upper3 : restart n ^ f ≤ (88 : ℕ)^39 :=
      (Nat.pow_le_pow_left restart88 f).trans (Nat.pow_le_pow_of_le (by decide) fmax)
    exact (not_lt_of_ge (upper3.trans lower3)) cubic

theorem hard_false_below {n : ℕ} (below : n < (2 : ℕ)^86) (L : ℕ) : (compute n L).hard=false := by
  by_cases inside : L≤n
  · by_contra h
    have selected : (compute n L).hard=true := Bool.eq_true_of_not_eq_false h
    have lower := ((hard_true n L inside).mp selected).1.trans inside
    exact (not_le_of_gt below) (hardDimension_lower lower)
  · have rejected : (BinaryArithmetic.lessEqual (BinaryNaturalView.encode L).1
      (BinaryNaturalView.encode n).1).1=false := by
      apply Bool.eq_false_iff.mpr
      intro accepted
      have fit : (compute n L).inside=true := accepted
      exact inside ((inside_true n L).mp fit)
    simp only [compute,rejected,Bool.false_eq_true,ite_false]

private theorem first_restart : restart ((2 : ℕ)^86)=88 := by
  have log : Nat.log 2 ((2 : ℕ)^86+2)=86 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  rw [restart,Nat.log2_eq_log_two,log]

private theorem first_fuel : fuel ((2 : ℕ)^86)=40 := by
  have log : Nat.log 88 (((2 : ℕ)^86)^3)=39 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  rw [fuel,first_restart,log]

private theorem first_cap : 64*cap ((2 : ℕ)^86)=(2 : ℕ)^86 := by
  rw [cap,first_fuel]
  decide

theorem hard_first : (compute ((2 : ℕ)^86) ((2 : ℕ)^86)).hard=true := by
  apply (hard_true _ _ le_rfl).mpr
  rw [first_cap]
  decide

theorem hard_first_level {L : ℕ} (inside : L ≤ (2 : ℕ)^86) :
    (compute ((2 : ℕ)^86) L).hard=true ↔ L=(2 : ℕ)^86 := by
  constructor
  · intro selected
    have enough := ((hard_true _ L inside).mp selected).1
    rw [first_cap] at enough
    exact le_antisymm inside enough
  · rintro rfl
    exact hard_first

end DirectedFlowCutGap.BinaryIntegerCutoff

namespace DirectedFlowCutGap.AddressedIntegerCutoff

open BinaryArithmetic RetainedGridState

theorem runBinaryWith_small (round : HardRound) {n : ℕ} (below : n < (2 : ℕ)^86)
    (T : ℕ) (adj : PairFlags n) (L : ℕ) (tape : Bits) :
    let gate := BinaryIntegerCutoff.compute n L
    let setup := gate.parameters.work+2*n+10
    runBinaryWith round T adj L tape=
      (some (⟨Vector.replicate n gate.inside,tape,setup⟩,gate.paid),setup+gate.paid) := by
  dsimp only
  have off : ¬(BinaryIntegerCutoff.compute n L).hard=true := by
    rw [BinaryIntegerCutoff.hard_false_below below L]
    decide
  by_cases inside : (BinaryIntegerCutoff.compute n L).inside=true
  · simp only [runBinaryWith,inside,dite_true,dite_eq_right off,Option.map_some]
  · have rejected : (BinaryIntegerCutoff.compute n L).inside=false := Bool.eq_false_iff.mpr inside
    simp only [runBinaryWith,rejected,Bool.false_eq_true,dite_false,Option.map_some]

end DirectedFlowCutGap.AddressedIntegerCutoff
