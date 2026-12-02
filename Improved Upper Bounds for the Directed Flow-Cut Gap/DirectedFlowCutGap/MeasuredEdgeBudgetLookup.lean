import DirectedFlowCutGap.UniversalEdgeBudgetProfile
import DirectedFlowCutGap.BinaryRawRational

/-! Make an exact query against a precomputed immutable budget table using
the charged binary rational comparisons. -/
namespace DirectedFlowCutGap.MeasuredEdgeBudgetLookup

open scoped NNReal NNRat
open RawNonnegativeRational (Code)
open RationalStrictBudget (Threshold)

inductive Entry where
  | never
  | always
  | finite (budget : Code) (includesEndpoint : Bool)

def Entry.fits (width : Nat) : Entry → Prop
  | .never | .always => True
  | .finite budget _ => budget.Bounded width

def packEntry : Option Threshold → Entry
  | none => .never
  | some threshold =>
    if h : 0 ≤ threshold.value then .finite (Code.ofNNRat ⟨threshold.value, h⟩) threshold.includesEndpoint
    else .always

def pack {m : Nat} (table : Vector (Option Threshold) m) : Vector Entry m :=
  ⟨table.toArray.map packEntry, by simp⟩

def test (budget : Code) : Entry → Bool × Nat
  | .never => (false, 1)
  | .always => (true, 1)
  | .finite endpoint true =>
    let ordered := BinaryRawRational.le endpoint budget
    (ordered.1, ordered.2 + 1)
  | .finite endpoint false =>
    let ordered := BinaryRawRational.le budget endpoint
    (!ordered.1, ordered.2 + 1)

private theorem test_value (option : Option Threshold) (budget : Code) :
    (test budget (packEntry option)).1 = RationalBudgetProfile.admitsRational option (budget.value : ℚ) := by
  cases option with
  | none => rfl
  | some threshold =>
    obtain ⟨r, endpoint⟩ := threshold
    apply Bool.eq_iff_iff.mpr
    by_cases sign : 0 ≤ r
    · let v : ℚ≥0 := ⟨r, sign⟩
      have packed : packEntry (some ⟨r, endpoint⟩) = .finite (Code.ofNNRat v) endpoint := by
        simp [packEntry, sign, v]
      rw [packed]
      cases endpoint
      · change (!(BinaryRawRational.le budget (Code.ofNNRat v)).1) = true ↔ _
        simp only [BinaryRawRational.le_value, Bool.not_eq_true', Bool.eq_false_iff,
          RationalBudgetProfile.admitsRational, Option.elim_some, decide_eq_true_eq,
          Bool.false_eq_true, false_and, or_false]
        change (¬ (budget.le (Code.ofNNRat v) = true)) ↔ r < (budget.value : ℚ)
        rw [Code.le_eq_true, Code.value_ofNNRat, not_le]
        rfl
      · change (BinaryRawRational.le (Code.ofNNRat v) budget).1 = true ↔ _
        simp only [BinaryRawRational.le_value, Code.le_eq_true, Code.value_ofNNRat,
          RationalBudgetProfile.admitsRational, Option.elim_some, decide_eq_true_eq, true_and]
        change r ≤ (budget.value : ℚ) ↔ _
        exact le_iff_lt_or_eq
    · have inside : r < (budget.value : ℚ) := (lt_of_not_ge sign).trans_le budget.value.coe_nonneg
      simp [packEntry, sign, test, RationalBudgetProfile.admitsRational, inside]

private theorem test_paid {width : Nat} {budget : Code} (fits : budget.Bounded width)
    (entry : Entry) (entryFits : entry.fits width) : (test budget entry).2 ≤ BinaryRawRational.budget width + 1 := by
  cases entry with
  | never | always => simp [test]
  | finite value closed =>
    cases closed
    · exact Nat.add_le_add_right (BinaryRawRational.le_paid fits entryFits) 1
    · exact Nat.add_le_add_right (BinaryRawRational.le_paid entryFits fits) 1

def selected {m : Nat} (table : Vector Entry m) (i : Nat) : Entry := table.toArray[i]?.getD .never

private theorem selected_pack {m : Nat} (table : Vector (Option Threshold) m) (i : Nat) :
    selected (pack table) i = packEntry (table.toArray[i]?.getD none) := by
  simp only [selected, pack, Array.getElem?_map]
  cases table.toArray[i]? <;> rfl

/-- Evaluate each record once and collect the comparison charges. -/
def lookup {m : Nat} (table : Vector Entry m) (budget : Code) : Nat × Nat :=
  let tested := (List.range m).map fun i => test budget (selected table i)
  (tested.countP Prod.fst, 1 + (tested.map fun found => found.2 + 2).sum)

theorem lookup_paid {m width : Nat} (table : Vector Entry m) (budget : Code) (fits : budget.Bounded width)
    (entries : ∀ i, (selected table i).fits width) :
    (lookup table budget).2 ≤ 1 + m * (BinaryRawRational.budget width + 3) := by
  let fees := ((List.range m).map fun i => test budget (selected table i)).map fun found => found.2 + 2
  have paid (fee : Nat) (listed : fee ∈ fees) : fee ≤ BinaryRawRational.budget width + 3 := by
    obtain ⟨result, inTests, resultFee⟩ := List.mem_map.mp listed
    obtain ⟨i, _, iResult⟩ := List.mem_map.mp inTests
    rw [← resultFee, ← iResult]
    have bound := test_paid fits (selected table i) (entries i)
    omega
  have size : fees.length = m := by simp [fees]
  have total := List.sum_le_length_nsmul fees _ paid
  rw [size, nsmul_eq_mul] at total
  exact Nat.add_le_add_left total 1

theorem lookup_value {n : Nat} (table : Vector (Option Threshold) (n - 1)) (budget : Code) :
    (lookup (pack table) budget).1 = UniversalEdgeBudgetProfile.lookup table budget.value := by
  unfold lookup UniversalEdgeBudgetProfile.lookup
  dsimp only
  rw [List.countP_map]
  simp only [Function.comp_def, selected_pack, test_value, List.countP_eq_length_filter]
  let check (i : Nat) := RationalBudgetProfile.admitsRational (table.toArray[i]?.getD none) (budget.value : ℚ)
  have distinct : ((List.range (n - 1)).filter check).Nodup := List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup distinct, List.toFinset_filter, List.toFinset_range]

theorem lookup_exact (n : Nat) (budget : Code) :
    (lookup (pack (UniversalEdgeBudgetProfile.build n)) budget).1 = ExactFlowCutGap.efg n budget.value :=
  (lookup_value (UniversalEdgeBudgetProfile.build n) budget).trans (UniversalEdgeBudgetProfile.lookup_build n budget.value)

private theorem Entry.fits_mono {entry : Entry} {a b : Nat} (fits : entry.fits a) (width : a ≤ b) :
    entry.fits b := by
  cases entry with
  | never | always => trivial
  | finite _ _ => exact Code.bounded_mono fits width

theorem selected_profile_fits (n i : Nat) :
    (selected (pack (UniversalEdgeBudgetProfile.build n)) i).fits (RationalEdgeBudgetThreshold.thresholdBits n) := by
  rw [selected_pack]
  by_cases range : i < n - 1
  · have bound : i < (UniversalEdgeBudgetProfile.build n).toArray.size := by
      simpa only [Vector.size_toArray] using range
    rw [Array.getElem?_eq_getElem bound, Option.getD_some]
    cases entry : (UniversalEdgeBudgetProfile.build n).toArray[i] with
    | none => trivial
    | some t =>
      have found : (UniversalEdgeBudgetProfile.build n).get ⟨i, range⟩ = some t := entry
      have width := UniversalEdgeBudgetProfile.table_entry_width ⟨i, range⟩ found
      simp only [packEntry]
      split
      · exact width
      · trivial
  · have absent : (UniversalEdgeBudgetProfile.build n).toArray.size ≤ i := by
      simpa only [Vector.size_toArray] using le_of_not_gt range
    rw [Array.getElem?_eq_none_iff.mpr absent, Option.getD_none]
    trivial

theorem lookup_profile_paid (n : Nat) (budget : Code) {b : Nat} (fits : budget.Bounded b) :
    let width := max b (RationalEdgeBudgetThreshold.thresholdBits n)
    (lookup (pack (UniversalEdgeBudgetProfile.build n)) budget).2 ≤
      1 + (n - 1) * (BinaryRawRational.budget width + 3) := by
  exact lookup_paid _ _ (Code.bounded_mono fits (le_max_left ..))
    (fun i => Entry.fits_mono (selected_profile_fits n i) (le_max_right ..))

end DirectedFlowCutGap.MeasuredEdgeBudgetLookup
