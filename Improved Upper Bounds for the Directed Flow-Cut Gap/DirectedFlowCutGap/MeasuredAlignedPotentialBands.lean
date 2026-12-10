import DirectedFlowCutGap.AlignedPotentialBandFamily
import DirectedFlowCutGap.MeasuredClippedBandCut

/-! Retain each metered shift schedule once, then emit the aligned rows. -/
namespace DirectedFlowCutGap.MeasuredAlignedPotentialBands

open scoped BigOperators
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge)
open AlignedPotentialBandFamily (atShift shifts shifts_length)

private theorem schedule_length {n : Nat} (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (p : Fin n → Nat)
    (positive : 0 < value period) (clipped : ∀ v, p v ≤ value period) :
    (MeasuredBandSchedule.fixed period periodValue periodEq p positive clipped).1.length = n+1 := by
  rw [MeasuredBandSchedule.fixed_value]
  exact shifts_length p positive

private def schedule {n : Nat} (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (p : Fin n → Nat)
    (positive : 0 < value period) (clipped : ∀ v, p v ≤ value period) : Vector Nat (n+1) × Nat :=
  let row := MeasuredBandSchedule.fixed period periodValue periodEq p positive clipped
  (⟨row.1.toArray, by simpa only [List.size_toArray] using schedule_length period periodValue periodEq p positive clipped⟩,
    row.2+(n+1)+1)

private theorem schedule_lookup {n : Nat} (period : Bits) (p : Fin n → Nat)
    (positive : 0 < value period) (clipped : ∀ v, p v ≤ value period) (i : Fin (n+1)) :
    ((schedule period (value period) rfl p positive clipped).1.get i) = atShift p positive i := by
  let row := (MeasuredBandSchedule.fixed period (value period) rfl p positive clipped).1
  have valueEq : row = shifts p (value period) := MeasuredBandSchedule.fixed_value period (value period) rfl p positive clipped
  have leftSize : i.val < row.length := by rw [schedule_length]; exact i.isLt
  have rightSize : i.val < (shifts p (value period)).length := by rw [shifts_length p positive]; exact i.isLt
  have lookup : row[i.val] = (shifts p (value period))[i.val] := by
    have optional := congrArg (fun entries : List Nat => entries[i.val]?) valueEq
    simpa only [List.getElem?_eq_getElem leftSize,List.getElem?_eq_getElem rightSize,Option.some.injEq] using optional
  change (row.toArray)[i.val] = (shifts p (value period)).get (Fin.cast (shifts_length p positive).symm i)
  simpa only [List.getElem_toArray,List.get_eq_getElem,Fin.val_cast] using lookup

private theorem atShift_lt {n : Nat} (period : Bits) (p : Fin n → Nat) (positive : 0 < value period)
    (i : Fin (n+1)) : atShift p positive i < value period := by
  have listed : atShift p positive i ∈ shifts p (value period) := List.get_mem ..
  exact PotentialBandCut.break_lt positive (FloorFrequencyFamily.fixed_member listed)

def familyAtPeriod {n k : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat)
    (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period) :
    List (Finset (Edge n)) × Nat :=
  let schedules := Vector.ofFn fun j => schedule period periodValue periodEq (P j) positive (clipped j)
  let rows := Vector.ofFn fun i : Fin (n+1) =>
    MeasuredClippedBandCut.shiftedCut A P period (fun j => ((schedules.get j).1.get i))
  (List.ofFn fun i => (rows.get i).1,
    (∑ j : Fin k, (schedules.get j).2) + (∑ i : Fin (n+1), (rows.get i).2) + k+(n+1)+2)

def family {n k : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat) (period : Bits)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period) :
    List (Finset (Edge n)) × Nat :=
  familyAtPeriod A P period (value period) rfl positive clipped

theorem familyAtPeriod_eq {n k : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat)
    (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period) :
    familyAtPeriod A P period periodValue periodEq positive clipped = family A P period positive clipped := by
  subst periodValue
  rfl

theorem family_value {n k : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat) (period : Bits)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period) :
    (family A P period positive clipped).1 = AlignedPotentialBandFamily.family A P positive := by
  simp only [family,familyAtPeriod,AlignedPotentialBandFamily.family,Vector.get_ofFn,schedule_lookup]
  congr 1
  funext i
  exact MeasuredClippedBandCut.shiftedCut_value A P period
    (fun j => atShift (P j) positive i) (fun j => atShift_lt period (P j) positive i) clipped

def budget (n k width : Nat) : Nat :=
  k*(MeasuredBandSchedule.budget n width + 2*(n+1)+2) +
    (n+1)*MeasuredClippedBandCut.shiftedCutBudget n k width + k+(n+1)+2

theorem budget_mono {n m k l width limit : Nat} (vertices : n ≤ m)
    (groups : k ≤ l) (fits : width ≤ limit) : budget n k width ≤ budget m l limit := by
  have schedules := MeasuredBandSchedule.budget_mono vertices fits
  have emit := MeasuredClippedBandCut.shiftedCutBudget_mono vertices groups fits
  unfold budget
  gcongr

theorem family_paid {n k width : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat) (period : Bits)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period)
    (widthFit : period.length ≤ width) :
    (family A P period positive clipped).2 ≤ budget n k width := by
  have schedules : (∑ j : Fin k, (schedule period (value period) rfl (P j) positive (clipped j)).2) ≤
      k*(MeasuredBandSchedule.budget n width + 2*(n+1)+2) := by
    calc
      _ ≤ ∑ _j : Fin k, (MeasuredBandSchedule.budget n width + 2*(n+1)+2) :=
        Finset.sum_le_sum fun j _ => by
          have fixed := MeasuredBandSchedule.fixed_paid period (value period) rfl (P j) positive (clipped j) widthFit
          dsimp only [schedule]
          omega
      _ = _ := by simp
  have rows : (∑ i : Fin (n+1), (MeasuredClippedBandCut.shiftedCut A P period
      (fun j => (schedule period (value period) rfl (P j) positive (clipped j)).1.get i)).2) ≤
        (n+1)*MeasuredClippedBandCut.shiftedCutBudget n k width := by
    calc
      _ ≤ ∑ _i : Fin (n+1), MeasuredClippedBandCut.shiftedCutBudget n k width :=
        Finset.sum_le_sum fun i _ => MeasuredClippedBandCut.shiftedCut_paid A P period _ widthFit
          (fun j => by rw [schedule_lookup]; exact atShift_lt period (P j) positive i) clipped
      _ = _ := by simp
  simp only [family,familyAtPeriod,Vector.get_ofFn,budget]
  omega

end DirectedFlowCutGap.MeasuredAlignedPotentialBands
