import DirectedFlowCutGap.MachinePrefixDivision
import DirectedFlowCutGap.MeasuredCyclePhaseSchedule

/-! Reuse the retained addressed prefix residues for the measured phase
schedule. The final cut emission retains the reference bucket computation. -/
namespace DirectedFlowCutGap.MeasuredCyclePrefixFamily

open BinaryArithmetic (Bits value)
open WeightedCycleThresholdCut (mass shortFamily)

private theorem fold_add (xs : List ℕ) (start : ℕ) : xs.foldl (·+·) start = start+xs.sum := by
  induction xs generalizing start with
  | nil => simp
  | cons a tail ih => simp only [List.foldl_cons,List.sum_cons,ih,Nat.add_assoc]

theorem prefix_sum {n : ℕ} [NeZero n] (words : Vector Bits n) {stop : ℕ} (limit : stop ≤ n) :
    ((words.toList.map value).take stop).sum = mass (fun i => value (words.get i)) stop := by
  induction stop with
  | zero => simp [mass]
  | succ stop ih =>
    have inside : stop < n := limit
    have room : stop < (words.toList.map value).length := by simpa only [List.length_map,Vector.length_toList] using inside
    rw [List.take_succ_eq_append_getElem room,List.sum_append,List.sum_singleton,ih inside.le,WeightedCycleThresholdCut.mass_succ]
    simp only [List.getElem_map,Vector.getElem_toList]
    have index : Fin.ofNat n stop = ⟨stop,inside⟩ := Fin.ext (Nat.mod_eq_of_lt inside)
    rw [index]
    rfl

private theorem enough_residues {n : ℕ} (period : Bits) (words : Vector Bits n) (i : Fin n) :
    i.val < (MachinePrefixDivision.residues period words.toList).1.length := by
  rw [MachinePrefixDivision.residues_length,Vector.length_toList]
  exact i.isLt.trans (Nat.lt_succ_self n)

theorem residue_value {n : ℕ} [NeZero n] (period : Bits) (words : Vector Bits n) (i : Fin n) :
    (MachinePrefixDivision.residues period words.toList).1[i.val]'(enough_residues period words i) =
      mass (fun j => value (words.get j)) i.val%value period := by
  rw [List.getElem_of_eq (MachinePrefixDivision.residues_value period words.toList) (enough_residues period words i)]
  rw [List.getElem_map,List.getElem_scanl,fold_add,Nat.zero_add,prefix_sum words i.isLt.le]

def family {n : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits) (positive : 0 < value period) :
    List (Finset (Fin n × Fin n)) × ℕ :=
  let periodView := DirectNaturalView.decode period
  let found := MachinePrefixDivision.residues period words.toList
  let residues := fun i : Fin n => found.1[i.val]'(enough_residues period words i)
  have fit (i : Fin n) : residues i ≤ value period := by
    change (MachinePrefixDivision.residues period words.toList).1[i.val]'(enough_residues period words i) ≤ value period
    rw [residue_value]
    exact (Nat.mod_lt _ positive).le
  have same : periodView.1 = value period := by
    change (DirectNaturalView.decode period).1 = _
    rw [DirectNaturalView.decode_eq,BinaryNaturalView.decode_value]
  let reached := MeasuredCyclePhaseSchedule.family (fun i => value (words.get i)) period periodView.1 same residues positive fit
  (reached.1,periodView.2+found.2+reached.2+2)

theorem family_value {n : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits) (positive : 0 < value period) :
    (family words period positive).1 = shortFamily (fun i => value (words.get i)) (value period) :=
  MeasuredCyclePhaseSchedule.family_value _ _ _ _ _ _ _ (residue_value period words)

def budget (n width : ℕ) : ℕ :=
  16*(width+1)^2+MachinePrefixDivision.residueBudget n width+MeasuredBandSchedule.budget n width+2

theorem schedule_paid {n width : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits) (positive : 0 < value period)
    (periodFits : period.length ≤ width) (inputFits : ∀ w ∈ words.toList, w.length ≤ width) :
    (family words period positive).2 ≤ budget n width := by
  have decode : (DirectNaturalView.decode period).2 ≤ 16*(width+1)^2 := by
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid period).trans (by gcongr)
  have prefixFee := MachinePrefixDivision.residues_paid period words.toList positive periodFits inputFits
  rw [Vector.length_toList] at prefixFee
  unfold family budget
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add decode prefixFee)
    (MeasuredCyclePhaseSchedule.schedule_paid _ _ _ _ _ _ _ periodFits)) _

end DirectedFlowCutGap.MeasuredCyclePrefixFamily
