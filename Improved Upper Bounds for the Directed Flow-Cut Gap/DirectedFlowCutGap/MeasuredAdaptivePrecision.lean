import DirectedFlowCutGap.MeasuredEdgeBudgetLookup
import DirectedFlowCutGap.MeasuredPrecisionGap

/-! Read a packed budget profile and pay for the arithmetic selecting a
precision. Construction of the supplied profile is separate. -/
namespace DirectedFlowCutGap.MeasuredAdaptivePrecision

open scoped NNRat
open RawNonnegativeRational (Code)
open RationalStrictBudget (Threshold)
open MeasuredEdgeBudgetLookup (Entry pack packEntry selected lookup)
open UniversalEdgeBudgetProfile (choosePrecision)

def choose {n : Nat} (table : Vector Entry (n - 1)) (budget : Code) : Nat × Nat :=
  let unit := BinaryRawRational.le Code.one budget
  if unit.1 then
    let counted := lookup table budget
    let key := BinaryNaturalOperations.add counted.1 counted.1
    let paid := unit.2 + counted.2 + key.2 + 8
    match selected table key.1 with
    | .never | .always => (1, paid)
    | .finite endpoint _ =>
      let chosen := MeasuredPrecisionGap.choose budget endpoint
      (chosen.1, paid + chosen.2)
  else (1, unit.2 + 8)

private theorem unit_value (budget : Code) :
    (BinaryRawRational.le Code.one budget).1 = decide (1 ≤ budget.value) := by
  apply Bool.eq_iff_iff.mpr
  rw [BinaryRawRational.le_value, Code.le_eq_true, Code.value_one, decide_eq_true_eq]

private theorem selected_of_pack {m : Nat} (table : Vector (Option Threshold) m) (i : Nat) :
    selected (pack table) i = packEntry (table.toArray[i]?.getD none) := by
  simp only [selected, pack, Array.getElem?_map]
  cases table.toArray[i]? <;> rfl

theorem choose_value {n : Nat} (table : Vector (Option Threshold) (n - 1)) (budget : Code) :
    (choose (n := n) (pack table) budget).1 = choosePrecision table budget.value := by
  by_cases small : budget.value < 1
  · simp only [choose, unit_value, decide_eq_true_eq, ite_eq_right (not_le_of_gt small),
      choosePrecision, ite_eq_left small]
  · simp only [choose, unit_value, decide_eq_true_eq, ite_eq_left (le_of_not_gt small),
      BinaryNaturalOperations.add_value, MeasuredEdgeBudgetLookup.lookup_value, ← two_mul,
      choosePrecision, ite_eq_right small, selected_of_pack]
    generalize found : table.toArray[2 * UniversalEdgeBudgetProfile.lookup table budget.value]?.getD none = option
    cases option with
    | none => rfl
    | some t =>
      by_cases sign : 0 ≤ t.value
      · let q : ℚ≥0 := ⟨t.value, sign⟩
        have packed : packEntry (some t) = .finite (Code.ofNNRat q) t.includesEndpoint := by
          simp only [packEntry, dite_eq_left sign, q]
        have represented : ((Code.ofNNRat q).value : ℚ) = t.value :=
          congrArg (fun represented : ℚ≥0 => (represented : ℚ)) (Code.value_ofNNRat q)
        rw [packed]
        simpa only [represented] using (MeasuredPrecisionGap.choose_value budget (Code.ofNNRat q))
      · have below : t.value - (budget.value : ℚ) ≤ 0 := by linarith [budget.value.coe_nonneg]
        have ceiling := Nat.ceil_eq_zero.mpr (div_nonpos_of_nonneg_of_nonpos budget.value.coe_nonneg below)
        simp only [packEntry, dite_eq_right sign, ceiling, zero_add]

private theorem lookup_count {m : Nat} (table : Vector Entry m) (q : Code) : (lookup table q).1 ≤ m := by
  unfold lookup
  exact List.countP_le_length.trans (by simp)

def chargeBudget (n b : Nat) : Nat :=
  BinaryRawRational.budget b + (1 + (n - 1) * (BinaryRawRational.budget b + 3)) +
    (BinaryRawRational.budget n + 4) + MeasuredPrecisionGap.budget b + 8

theorem choose_paid {n b : Nat} (table : Vector Entry (n - 1)) (budget : Code)
    (fits : budget.Bounded b) (entries : ∀ i, (selected table i).fits b) :
    (choose (n := n) table budget).2 ≤ chargeBudget n b := by
  let unit := BinaryRawRational.le Code.one budget
  let counted := lookup table budget
  let key := BinaryNaturalOperations.add counted.1 counted.1
  have unitPaid : unit.2 ≤ BinaryRawRational.budget b :=
    BinaryRawRational.le_paid (Code.bounded_mono Code.bounded_one (Nat.zero_le _)) fits
  have lookupPaid : counted.2 ≤ 1 + (n - 1) * (BinaryRawRational.budget b + 3) :=
    MeasuredEdgeBudgetLookup.lookup_paid table budget fits entries
  have indexWidth : counted.1.size ≤ n :=
    (BinaryNaturalOperations.size_le_self _).trans ((lookup_count table budget).trans (Nat.sub_le ..))
  have indexPaid : key.2 ≤ BinaryRawRational.budget n + 4 :=
    BinaryNaturalOperations.add_paid indexWidth indexWidth
  unfold choose
  dsimp only
  split
  · change (match selected table key.1 with
      | .never | .always => (1, unit.2 + counted.2 + key.2 + 8)
      | .finite endpoint _ =>
        let chosen := MeasuredPrecisionGap.choose budget endpoint
        (chosen.1, unit.2 + counted.2 + key.2 + 8 + chosen.2)).2 ≤ _
    cases entry : selected table key.1 with
    | never | always =>
      change unit.2 + counted.2 + key.2 + 8 ≤ _
      unfold chargeBudget
      omega
    | finite endpoint closed =>
      have bound : endpoint.Bounded b := by simpa only [entry, Entry.fits] using entries key.1
      have paid := MeasuredPrecisionGap.choose_paid fits bound
      change unit.2 + counted.2 + key.2 + 8 + (MeasuredPrecisionGap.choose budget endpoint).2 ≤ _
      unfold chargeBudget
      omega
  · change unit.2 + 8 ≤ _
    unfold chargeBudget
    omega

theorem choose_width {n b : Nat} (table : Vector Entry (n - 1)) (budget : Code)
    (fits : budget.Bounded b) (entries : ∀ i, (selected table i).fits b) :
    (choose (n := n) table budget).1.size ≤ 2*b+2 := by
  unfold choose
  dsimp only
  split
  · set key := (BinaryNaturalOperations.add (lookup table budget).1 (lookup table budget).1).1
    cases entry : selected table key with
    | never | always => simp
    | finite endpoint closed =>
      have bound : endpoint.Bounded b := by simpa only [entry, Entry.fits] using entries key
      simpa only [entry] using MeasuredPrecisionGap.choose_width fits bound
  · simp

private theorem canonical_fields (n b : Nat) (i : Nat) :
    (selected (pack (UniversalEdgeBudgetProfile.build n)) i).fits
      (max b (RationalEdgeBudgetThreshold.thresholdBits n)) := by
  have intrinsic := MeasuredEdgeBudgetLookup.selected_profile_fits n i
  cases kind : selected (pack (UniversalEdgeBudgetProfile.build n)) i with
  | never | always => trivial
  | finite endpoint closed =>
    have fits : endpoint.Bounded (RationalEdgeBudgetThreshold.thresholdBits n) := by simpa only [kind, Entry.fits] using intrinsic
    exact Code.bounded_mono fits (le_max_right ..)

theorem choose_profile_paid (n : Nat) (budget : Code) {b : Nat} (fits : budget.Bounded b) :
    let width := max b (RationalEdgeBudgetThreshold.thresholdBits n)
    (choose (n := n) (pack (UniversalEdgeBudgetProfile.build n)) budget).2 ≤ chargeBudget n width :=
  choose_paid _ _ (Code.bounded_mono fits (le_max_left ..)) (canonical_fields n b)

theorem choose_profile_width (n : Nat) (budget : Code) {b : Nat} (fits : budget.Bounded b) :
    let width := max b (RationalEdgeBudgetThreshold.thresholdBits n)
    (choose (n := n) (pack (UniversalEdgeBudgetProfile.build n)) budget).1.size ≤ 2*width+2 :=
  choose_width _ _ (Code.bounded_mono fits (le_max_left ..)) (canonical_fields n b)

end DirectedFlowCutGap.MeasuredAdaptivePrecision
