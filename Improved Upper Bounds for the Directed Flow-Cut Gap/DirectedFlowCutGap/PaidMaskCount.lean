import DirectedFlowCutGap.MeasuredCommonArcs
import DirectedFlowCutGap.BinaryVectorAccess

/-! Count the selected arc entries with actual paid binary increments. -/
namespace DirectedFlowCutGap.PaidMaskCount

open BinaryArithmetic (Bits value increment increment_spec)
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge)
open MeasuredCommonArcs (maskSupport)

def tally : Bits → Bits × Nat
  | [] => ([], 4)
  | bit :: rest =>
    let after := tally rest
    let next := increment bit after.1
    (next.1, after.2 + next.2 + 4)

def tallyBudget (length : Nat) : Nat := 8 * length * (length + 1) + 4 * (length + 1)

theorem tally_spec (source : Bits) :
    value (tally source).1 = source.countP id ∧
      (tally source).1.length ≤ source.length ∧ (tally source).2 ≤ tallyBudget source.length := by
  induction source with
  | nil => decide
  | cons bit rest ih =>
    obtain ⟨val, bits, fee⟩ := ih
    obtain ⟨next, size, paid⟩ := increment_spec bit (tally rest).1
    simp only [tally, List.length_cons]
    refine ⟨?_, by omega, ?_⟩
    · rw [next, val]
      cases bit <;> simp
    · have growth : tallyBudget rest.length + 8 * (rest.length + 1) + 4 ≤
          tallyBudget (rest.length + 1) := by
        unfold tallyBudget
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
        omega
      exact (Nat.add_le_add_right (Nat.add_le_add fee
        (paid.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right bits 1)))) 4).trans growth

private def flags {n : Nat} (mask : Adjacency n) : Bits :=
  (RetainedTapeInput.allPairs n).map fun e => mask[e.1.val][e.2.val]

private theorem flags_count {n : Nat} (mask : Adjacency n) :
    (flags mask).countP id = (maskSupport mask).card := by
  rw [flags, List.countP_map]
  let labels := RetainedTapeInput.allPairs n
  let included (e : Edge n) := mask[e.1.val][e.2.val]
  change labels.countP included = _
  rw [List.countP_eq_length_filter]
  have listSupport : (labels.filter included).toFinset = maskSupport mask := by
    ext e
    simp [labels, included, RetainedTapeInput.mem_allPairs]
  have nodup := (RetainedTapeInput.allPairs_nodup n).filter included
  rw [← List.toFinset_card_of_nodup nodup, listSupport]

def run {n : Nat} (mask : Adjacency n) : Bits × Nat :=
  let result := tally (flags mask)
  (result.1, result.2 + 6 * n * n + 4)

def budget (n : Nat) : Nat := tallyBudget (n * n) + 6 * n * n + 4

theorem run_spec {n : Nat} (mask : Adjacency n) :
    value (run mask).1 = (maskSupport mask).card ∧
      (run mask).1.length ≤ n * n ∧ (run mask).2 ≤ budget n := by
  have length : (flags mask).length = n * n := by
    simp [flags, RetainedTapeInput.allPairs]
  obtain ⟨val, size, paid⟩ := tally_spec (flags mask)
  rw [flags_count] at val
  rw [length] at size paid
  exact ⟨val, size, Nat.add_le_add_right (Nat.add_le_add_right paid _) _⟩

private def checkedFlags {n : Nat} (mask : Adjacency n) : List (Bool × Nat) :=
  (RetainedTapeInput.allPairs n).map fun e => BinaryVectorAccess.readMatrix mask e.1 e.2

def runChecked {n : Nat} (mask : Adjacency n) : Bits × Nat :=
  let checked := checkedFlags mask
  let result := tally (checked.map Prod.fst)
  (result.1, result.2 + 6 * n * n + 4 + (checked.map Prod.snd).sum)

def budgetChecked (n width : Nat) : Nat := budget n + n * n * (2 * BinaryVectorAccess.budget width)

theorem run_checked_spec {n width : Nat} (mask : Adjacency n) (dimension : n.size ≤ width) :
    value (runChecked mask).1 = (maskSupport mask).card ∧
      (runChecked mask).1.length ≤ n*n ∧ (runChecked mask).2 ≤ budgetChecked n width := by
  have same : (checkedFlags mask).map Prod.fst = flags mask := by
    simp [checkedFlags, flags, List.map_map, Function.comp_def]
  let fees := (checkedFlags mask).map Prod.snd
  have each (fee : Nat) (member : fee ∈ fees) : fee ≤ 2 * BinaryVectorAccess.budget width := by
    obtain ⟨entry, occurs, rfl⟩ := List.mem_map.mp member
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp occurs
    exact BinaryVectorAccess.readMatrix_paid mask e.1 e.2 dimension dimension
  have amount : fees.length = n*n := by simp [fees, checkedFlags, RetainedTapeInput.allPairs]
  have paid := List.sum_le_length_nsmul fees _ each
  rw [amount, nsmul_eq_mul] at paid
  obtain ⟨count, length, tallyFee⟩ := run_spec mask
  simp only [runChecked, same]
  exact ⟨count, length, Nat.add_le_add tallyFee paid⟩

end DirectedFlowCutGap.PaidMaskCount
