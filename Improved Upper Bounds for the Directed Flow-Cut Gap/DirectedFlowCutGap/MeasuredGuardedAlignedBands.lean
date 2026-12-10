import DirectedFlowCutGap.MeasuredAlignedOriginalQuota
import DirectedFlowCutGap.MeasuredAlignedPotentialBands
import DirectedFlowCutGap.MeasuredAlignedQuotaCheck

/-! Check original arc allowances before emitting the aligned cut masks. -/
namespace DirectedFlowCutGap.MeasuredGuardedAlignedBands

open scoped BigOperators
open BinaryArithmetic (Bits value value_lt)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)

private def quotas {n : Nat} (period : Bits) (factor : Nat) (w : Weights n) :=
  Vector.ofFn fun u : Fin n => Vector.ofFn fun v : Fin n =>
    MeasuredAlignedOriginalQuota.quota period factor ((w.get u).get v)

/-- Compute the budgets and check the original arcs before building any cut. -/
def runAtPeriod {n k : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat)
    (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period)
    (factor : Nat) (w : Weights n) : Option (List (Finset (Edge n))) × Nat :=
  let allowances := quotas period factor w
  let checked := MeasuredAlignedQuotaCheck.check A P (fun e => ((allowances.get e.1).get e.2).1)
  let fee := (∑ u : Fin n, ∑ v : Fin n, ((allowances.get u).get v).2) + n*n+n+checked.2+2
  if checked.1 then
    let cuts := MeasuredAlignedPotentialBands.familyAtPeriod A P period periodValue periodEq positive clipped
    (some cuts.1, fee+cuts.2)
  else (none, fee)

def run {n k : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat) (period : Bits)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period)
    (factor : Nat) (w : Weights n) : Option (List (Finset (Edge n))) × Nat :=
  runAtPeriod A P period (value period) rfl positive clipped factor w

theorem runAtPeriod_eq {n k : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat)
    (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period)
    (factor : Nat) (w : Weights n) :
    runAtPeriod A P period periodValue periodEq positive clipped factor w = run A P period positive clipped factor w := by
  subst periodValue
  rfl

theorem run_value {n k : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat) (period : Bits)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period)
    (factor : Nat) (w : Weights n) (periodEq : value period = RationalComputedPotential.period w) :
    (run A P period positive clipped factor w).1 =
      AlignedPotentialBandFamily.checkedFamily A P positive
        (fun e => 4*factor*RationalComputedPotential.scaled w e) := by
  let allowances := quotas period factor w
  let quota : Edge n → Nat := fun e => ((allowances.get e.1).get e.2).1
  have quota_eq (e : Edge n) : quota e = 4*factor*RationalComputedPotential.scaled w e := by
    simp only [quota,allowances,quotas,Vector.get_ofFn]
    exact MeasuredAlignedOriginalQuota.quota_original period factor w e periodEq
  have pass := MeasuredAlignedQuotaCheck.check_value A P quota
  simp only [quota_eq] at pass
  let fee := (∑ u : Fin n, ∑ v : Fin n, ((allowances.get u).get v).2) + n*n+n+
    (MeasuredAlignedQuotaCheck.check A P quota).2+2
  let cuts := MeasuredAlignedPotentialBands.family A P period positive clipped
  change (if (MeasuredAlignedQuotaCheck.check A P quota).1 = true then (some cuts.1,fee+cuts.2)
    else (none,fee)).1 =
    if ∀ e : Edge n, A[e.1.val][e.2.val] = true →
        (∑ j, (P j e.2-P j e.1)) ≤ 4*factor*RationalComputedPotential.scaled w e then
      some (AlignedPotentialBandFamily.family A P positive) else none
  by_cases fits : ∀ e : Edge n, A[e.1.val][e.2.val] = true →
      (∑ j, (P j e.2-P j e.1)) ≤ 4*factor*RationalComputedPotential.scaled w e
  · have accepted := pass.mpr fits
    rw [ite_eq_left accepted, ite_eq_left fits]
    exact congrArg some (MeasuredAlignedPotentialBands.family_value A P period positive clipped)
  · have refused : ¬ (MeasuredAlignedQuotaCheck.check A P quota).1 = true := fun h => fits (pass.mp h)
    rw [ite_eq_right refused, ite_eq_right fits]

def budget (n k width : Nat) : Nat :=
  n*n*MeasuredAlignedOriginalQuota.budget width + n*n+n +
    MeasuredAlignedQuotaCheck.budget n k (3*width)+2 + MeasuredAlignedPotentialBands.budget n k width

theorem budget_mono {n m k l width limit : Nat}
    (dimensions : n ≤ m) (groups : k ≤ l) (fits : width ≤ limit) :
    budget n k width ≤ budget m l limit := by
  have scan := MeasuredAlignedQuotaCheck.budget_mono dimensions groups (Nat.mul_le_mul_left 3 fits)
  have cuts := MeasuredAlignedPotentialBands.budget_mono dimensions groups fits
  unfold budget MeasuredAlignedOriginalQuota.budget
  gcongr

theorem run_paid {n k width : Nat} (A : Adjacency n) (P : Fin k → Fin n → Nat) (period : Bits)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period)
    (factor : Nat) (w : Weights n) (periodFit : period.length ≤ width) (factorFit : (4*factor).size ≤ width)
    (fields : ∀ u v : Fin n, StoredBounded ((w.get u).get v) width) :
    (run A P period positive clipped factor w).2 ≤ budget n k width := by
  let allowances := quotas period factor w
  let quota : Edge n → Nat := fun e => ((allowances.get e.1).get e.2).1
  have perArc (u v : Fin n) :
      ((allowances.get u).get v).1.size ≤ 3*width ∧
      ((allowances.get u).get v).2 ≤ MeasuredAlignedOriginalQuota.budget width := by
    simp only [allowances,quotas,Vector.get_ofFn]
    exact MeasuredAlignedOriginalQuota.quota_paid periodFit (fields u v).1 (fields u v).2 factorFit
  have quotaWork : (∑ u : Fin n, ∑ v : Fin n, ((allowances.get u).get v).2) ≤
      n*n*MeasuredAlignedOriginalQuota.budget width := by
    calc
      _ ≤ ∑ _u : Fin n, ∑ _v : Fin n, MeasuredAlignedOriginalQuota.budget width :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (perArc u v).2
      _ = _ := by simp [Nat.mul_assoc]
  have coord (j : Fin k) (v : Fin n) : (P j v).size ≤ 3*width :=
    ((Nat.size_le_size (clipped j v)).trans ((Nat.size_le.mpr (value_lt period)).trans periodFit)).trans (by omega)
  have checkWork := MeasuredAlignedQuotaCheck.check_paid A P quota coord (fun e => (perArc e.1 e.2).1)
  have cutWork := MeasuredAlignedPotentialBands.family_paid A P period positive clipped periodFit
  unfold run runAtPeriod
  dsimp only
  split
  · change (∑ u : Fin n, ∑ v : Fin n, ((allowances.get u).get v).2) + n*n+n+
        (MeasuredAlignedQuotaCheck.check A P quota).2+2+
        (MeasuredAlignedPotentialBands.family A P period positive clipped).2 ≤ budget n k width
    unfold budget
    omega
  · change (∑ u : Fin n, ∑ v : Fin n, ((allowances.get u).get v).2) + n*n+n+
        (MeasuredAlignedQuotaCheck.check A P quota).2+2 ≤ budget n k width
    unfold budget
    omega

end DirectedFlowCutGap.MeasuredGuardedAlignedBands
