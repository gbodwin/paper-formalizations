import DirectedFlowCutGap.BinaryNaturalView
import DirectedFlowCutGap.MeasuredCompatiblePlacement
import DirectedFlowCutGap.MeasuredClippedMin

/-! Charge the reached cross-target checks on the retained coordinate table. -/
namespace DirectedFlowCutGap.MeasuredCompatibleSources

open BinaryArithmetic (lessEqual lessEqual_spec)
open BinaryNaturalView (encode encode_value encode_bits encode_paid)
open MeasuredCompatiblePlacement (testAll testAll_value testAll_paid)

private def coordinateCheck {n : Nat} (period : Nat) (flag : Fin n → Bool)
    (coordinate : Fin n → Nat) (target : Fin n) : Bool × Nat :=
  if flag target then
    let left := encode period
    let right := encode (coordinate target)
    let compared := lessEqual left.1 right.1
    (compared.1, left.2+right.2+compared.2+4)
  else (true,2)

private theorem coordinateCheck_value {n : Nat} (period : Nat) (flag : Fin n → Bool)
    (coordinate : Fin n → Nat) (target : Fin n) :
    (coordinateCheck period flag coordinate target).1 = true ↔
      (flag target = true → period ≤ coordinate target) := by
  cases reached : flag target <;>
    simp [coordinateCheck, reached, (lessEqual_spec _ _).1, encode_value]

private def coordinateBudget (width : Nat) : Nat :=
  32*(width+1)^2+17*(width+1)+4

private theorem coordinateCheck_paid {n width : Nat} (period : Nat) (flag : Fin n → Bool)
    (coordinate : Fin n → Nat) (target : Fin n) (periodFit : period.size ≤ width)
    (coordFit : (coordinate target).size ≤ width) :
    (coordinateCheck period flag coordinate target).2 ≤ coordinateBudget width := by
  by_cases reached : flag target = true
  · let left := encode period
    let right := encode (coordinate target)
    have leftLength : left.1.length ≤ width := by
      simpa only [left, encode_bits, Nat.size_eq_bits_len] using periodFit
    have rightLength : right.1.length ≤ width := by
      simpa only [right, encode_bits, Nat.size_eq_bits_len] using coordFit
    have leftFee : left.2 ≤ 16*(width+1)^2 := (encode_paid _).trans (by gcongr)
    have rightFee : right.2 ≤ 16*(width+1)^2 := (encode_paid _).trans (by gcongr)
    have compare := (lessEqual_spec left.1 right.1).2.trans
      (Nat.mul_le_mul_left 17 (Nat.add_le_add_right (max_le leftLength rightLength) 1))
    rw [coordinateCheck, ite_eq_left reached]
    change left.2+right.2+(lessEqual left.1 right.1).2+4 ≤ coordinateBudget width
    unfold coordinateBudget
    omega
  · simp only [coordinateCheck, ite_eq_right reached, coordinateBudget]
    omega

private def allTargets {n : Nat} (period : Nat) (flag : Fin n → Bool)
    (coordinate : Fin n → Nat) : Bool × Nat :=
  testAll (coordinateCheck period flag coordinate) (List.finRange n)

private theorem allTargets_value {n : Nat} (period : Nat) (flag : Fin n → Bool)
    (coordinate : Fin n → Nat) :
    (allTargets period flag coordinate).1 =
      ((List.finRange n).filter flag).all (fun t => decide (period ≤ coordinate t)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [allTargets, testAll_value, List.all_eq_true, List.mem_filter, decide_eq_true_eq,
    coordinateCheck_value]
  constructor
  · intro checked t member
    exact checked t member.1 member.2
  · intro checked t member reaches
    exact checked t ⟨member,reaches⟩

private def pair {n : Nat} (period : Nat) (flag : Fin n → Fin n → Bool)
    (coords : Fin n → Fin n → Nat) (s r : Fin n) : Bool × Nat :=
  let forward := allTargets period (flag s) (coords r)
  if forward.1 then
    let backward := allTargets period (flag r) (coords s)
    (backward.1, forward.2+backward.2+2)
  else (false, forward.2+2)

theorem pair_value {n : Nat} (period : Nat) (flag : Fin n → Fin n → Bool)
    (coords : Fin n → Fin n → Nat) (s r : Fin n) :
    (pair period flag coords s r).1 =
      (((List.finRange n).filter (flag s)).all (fun t => decide (period ≤ coords r t)) &&
       ((List.finRange n).filter (flag r)).all (fun t => decide (period ≤ coords s t))) := by
  simp only [pair, ← allTargets_value]
  cases (allTargets period (flag s) (coords r)).1 <;> simp

private def pairBudget (n width : Nat) : Nat := 2*(n*(coordinateBudget width+2)+1)+2

private theorem pair_paid {n width : Nat} (period : Nat) (flag : Fin n → Fin n → Bool)
    (coords : Fin n → Fin n → Nat) (s r : Fin n) (periodFit : period.size ≤ width)
    (coordsFit : ∀ u v, (coords u v).size ≤ width) :
    (pair period flag coords s r).2 ≤ pairBudget n width := by
  have left := testAll_paid (coordinateCheck period (flag s) (coords r)) (coordinateBudget width)
    (fun t => coordinateCheck_paid period (flag s) (coords r) t periodFit (coordsFit r t)) (List.finRange n)
  have right := testAll_paid (coordinateCheck period (flag r) (coords s)) (coordinateBudget width)
    (fun t => coordinateCheck_paid period (flag r) (coords s) t periodFit (coordsFit s t)) (List.finRange n)
  simp only [List.length_finRange] at left right
  change (allTargets period (flag s) (coords r)).2 ≤ _ at left
  change (allTargets period (flag r) (coords s)).2 ≤ _ at right
  unfold pair pairBudget
  dsimp only
  split <;> omega

private def sourceRows {n : Nat} (flag : Fin n → Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter (fun s => (List.finRange n).any (flag s))

/-- Include a fixed allowance for selecting the source rows from the retained flags. -/
def group {n : Nat} (period : Nat) (flag : Fin n → Fin n → Bool)
    (coords : Fin n → Fin n → Nat) : List (List (Fin n)) × Nat :=
  let formed := MeasuredCompatiblePlacement.group (pair period flag coords) (sourceRows flag)
  (formed.1, formed.2+n*(n+2)+2)

theorem group_value {n : Nat} (period : Nat) (flag : Fin n → Fin n → Bool)
    (coords : Fin n → Fin n → Nat) :
    (group period flag coords).1 =
      MeasuredCompatiblePlacement.reference (fun s r =>
        (((List.finRange n).filter (flag s)).all (fun t => decide (period ≤ coords r t)) &&
         ((List.finRange n).filter (flag r)).all (fun t => decide (period ≤ coords s t))))
        ((List.finRange n).filter (fun s => (List.finRange n).any (flag s))) := by
  simp only [group, MeasuredCompatiblePlacement.group_value, pair_value, sourceRows]

def groupBudget (n width : Nat) : Nat :=
  MeasuredCompatiblePlacement.budget n (pairBudget n width)+n*(n+2)+2

theorem group_paid {n width : Nat} (period : Nat) (flag : Fin n → Fin n → Bool)
    (coords : Fin n → Fin n → Nat) (periodFit : period.size ≤ width)
    (coordsFit : ∀ u v, (coords u v).size ≤ width) :
    (group period flag coords).2 ≤ groupBudget n width := by
  have rows : (sourceRows flag).length ≤ n := by
    simpa only [sourceRows, List.length_finRange] using List.length_filter_le
      (fun s => (List.finRange n).any (flag s)) (List.finRange n)
  have work := MeasuredCompatiblePlacement.group_paid (pair period flag coords) (pairBudget n width)
    (fun s r => pair_paid period flag coords s r periodFit coordsFit) (sourceRows flag)
  have envelope : MeasuredCompatiblePlacement.budget (sourceRows flag).length (pairBudget n width) ≤
      MeasuredCompatiblePlacement.budget n (pairBudget n width) := by
    unfold MeasuredCompatiblePlacement.budget
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add_right (work.trans envelope) _) _

theorem group_shape {n : Nat} (period : Nat) (flag : Fin n → Fin n → Bool)
    (coords : Fin n → Fin n → Nat) :
    (group period flag coords).1.length ≤ 2*n ∧
      ∀ g ∈ (group period flag coords).1, g.length ≤ 2*n := by
  have rows : (sourceRows flag).length ≤ n := by
    simpa only [sourceRows, List.length_finRange] using List.length_filter_le
      (fun s => (List.finRange n).any (flag s)) (List.finRange n)
  have shape := MeasuredCompatiblePlacement.group_shape (pair period flag coords) (sourceRows flag)
  exact ⟨shape.1.trans (Nat.mul_le_mul_left 2 rows),
    fun g member => (shape.2 g member).trans (Nat.mul_le_mul_left 2 rows)⟩

theorem groupBudget_mono {n m width limit : Nat} (vertices : n ≤ m) (fits : width ≤ limit) :
    groupBudget n width ≤ groupBudget m limit := by
  unfold groupBudget MeasuredCompatiblePlacement.budget pairBudget coordinateBudget
  gcongr

end DirectedFlowCutGap.MeasuredCompatibleSources
