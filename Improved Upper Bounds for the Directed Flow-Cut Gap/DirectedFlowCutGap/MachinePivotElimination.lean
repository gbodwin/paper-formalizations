import DirectedFlowCutGap.MachineTerminalElimination

/-! Check every elimination pivot and final constant with addressed sign
tables. Endpoint division and row combination retain their stored-row ledger. -/
namespace DirectedFlowCutGap.MachinePivotElimination

open MeasuredRationalRows (Row)
open MeasuredSignedRational (decode negate stepBudget)
open BinaryRational (StoredBounded)
open MachineSignedRationalCompare (isNegative signBudget)

private structure Partition (n : ℕ) where
  equal : List (Row (n+1))
  lower : List (Row (n+1))
  upper : List (Row (n+1))
  work : ℕ

private def classify {n : ℕ} : List (Row (n+1)) → Partition n
  | [] => ⟨[],[],[],0⟩
  | r::rest =>
    let tail := classify rest
    let pivot := r.coeff.get 0
    let positive := isNegative (negate pivot)
    if positive.1 then {tail with lower := r::tail.lower,work := positive.2+tail.work+4}
    else
      let negative := isNegative pivot
      let fee := positive.2+negative.2+tail.work+4
      if negative.1 then {tail with upper := r::tail.upper,work := fee}
      else {tail with equal := r::tail.equal,work := fee}

private theorem classify_value {n : ℕ} (rows : List (Row (n+1))) :
    let checked := classify rows
    let decoded := rows.map Row.decode
    checked.equal.map Row.decode = RationalFourierMotzkin.equalRows decoded ∧
    checked.lower.map Row.decode = RationalFourierMotzkin.lowerRows decoded ∧
    checked.upper.map Row.decode = RationalFourierMotzkin.upperRows decoded := by
  induction rows with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons r rest prior =>
    obtain ⟨equal,lower,upper⟩ := prior
    let pivot := r.coeff.get 0
    have pos : (isNegative (negate pivot)).1 = true ↔ 0 < r.decode.coeff 0 := by
      rw [MachineSignedRationalCompare.isNegative_value,MeasuredSignedRational.negate_value]
      change -decode pivot < 0 ↔ 0 < decode pivot
      exact neg_lt_zero
    have neg : (isNegative pivot).1 = true ↔ r.decode.coeff 0 < 0 :=
      MachineSignedRationalCompare.isNegative_value pivot
    by_cases positive : 0 < r.decode.coeff 0
    · have nonzero := ne_of_gt positive
      have notNegative := not_lt_of_ge positive.le
      simp [classify,pivot,pos.mpr positive,equal,lower,upper,RationalFourierMotzkin.equalRows,
        RationalFourierMotzkin.lowerRows,RationalFourierMotzkin.upperRows,positive,notNegative,nonzero]
    · have notPositive := Bool.eq_false_of_not_eq_true (positive ∘ pos.mp)
      by_cases negative : r.decode.coeff 0 < 0
      · have nonzero := ne_of_lt negative
        simp [classify,pivot,notPositive,neg.mpr negative,equal,lower,upper,RationalFourierMotzkin.equalRows,
          RationalFourierMotzkin.lowerRows,RationalFourierMotzkin.upperRows,positive,negative,nonzero]
      · have notNegative := Bool.eq_false_of_not_eq_true (negative ∘ neg.mp)
        have isZero : r.decode.coeff 0 = 0 := le_antisymm (le_of_not_gt positive) (le_of_not_gt negative)
        simp [classify,pivot,notPositive,notNegative,equal,lower,upper,RationalFourierMotzkin.equalRows,
          RationalFourierMotzkin.lowerRows,RationalFourierMotzkin.upperRows,isZero]

private def tailRow {n : ℕ} (r : Row (n+1)) : Row n :=
  ⟨Vector.ofFn (fun i => r.coeff.get i.succ),r.constant⟩

private theorem tail_value {n : ℕ} (r : Row (n+1)) : (tailRow r).decode = r.decode.tail := by
  unfold tailRow MeasuredRationalRows.Row.decode RationalFourierMotzkin.Row.tail
  congr 1
  funext i
  change decode ((Vector.ofFn fun j : Fin n => r.coeff.get j.succ)[i.val]) = _
  rw [Vector.getElem_ofFn]
  rfl

private theorem endpoint_exact {n : ℕ} (r : Row (n+1)) :
    (MeasuredRationalRows.endpoint r).1.decode = r.decode.endpoint := by
  rw [MeasuredRationalRows.endpoint_value]
  rfl

private theorem difference_exact {n : ℕ} (r s : Row n) :
    (MeasuredRationalRows.sub r s).1.decode = r.decode.sub s.decode :=
  MeasuredRationalRows.sub_value r s

/-- Exact endpoint and difference kernels with width-sensitive work bounds. -/
structure Arithmetic where
  stepBudget : ℕ → ℕ
  endpoint {n : ℕ} : Row (n+1) → Row n × ℕ
  difference {n : ℕ} : Row n → Row n → Row n × ℕ
  endpoint_value : ∀ {n : ℕ} (r : Row (n+1)), (endpoint r).1.decode = r.decode.endpoint
  difference_value : ∀ {n : ℕ} (r s : Row n), (difference r s).1.decode = r.decode.sub s.decode
  endpoint_bounds : ∀ {n width : ℕ} {r : Row (n+1)}, r.Fits width →
    (endpoint r).1.Fits (3*width+2) ∧ (endpoint r).2 ≤ (n+1)*stepBudget width
  difference_bounds : ∀ {n width : ℕ} {r s : Row n}, r.Fits width → s.Fits width →
    (difference r s).1.Fits (3*width+2) ∧ (difference r s).2 ≤ (n+1)*stepBudget width

private def recordedArithmetic : Arithmetic where
  stepBudget := stepBudget
  endpoint := MeasuredRationalRows.endpoint
  difference := MeasuredRationalRows.sub
  endpoint_value := endpoint_exact
  difference_value := difference_exact
  endpoint_bounds := MeasuredRationalRows.endpoint_bounds
  difference_bounds := MeasuredRationalRows.sub_bounds

def projectWith (arithmetic : Arithmetic) {n : ℕ} (rows : List (Row (n+1))) : List (Row n) × ℕ :=
  let selected := classify rows
  let lowers := selected.lower.map arithmetic.endpoint
  let uppers := selected.upper.map arithmetic.endpoint
  let pairs := lowers.flatMap fun l => uppers.map fun u => arithmetic.difference u.1 l.1
  (selected.equal.map tailRow++pairs.map Prod.fst,
    selected.work+(lowers.map Prod.snd).sum+(uppers.map Prod.snd).sum+(pairs.map Prod.snd).sum)

theorem projectWith_value (arithmetic : Arithmetic) {n : ℕ} (rows : List (Row (n+1))) :
    (projectWith arithmetic rows).1.map Row.decode = RationalFourierMotzkin.reduce (rows.map Row.decode) := by
  obtain ⟨equal,lower,upper⟩ := classify_value rows
  simp only [projectWith,RationalFourierMotzkin.reduce_unstored,List.map_append,List.map_flatMap,List.flatMap_map,
    List.map_map,Function.comp_def,tail_value,arithmetic.difference_value,arithmetic.endpoint_value]
  rw [← equal,← lower,← upper]
  simp only [List.map_map,List.flatMap_map,Function.comp_def]

def infeasibleWith (arithmetic : Arithmetic) : (n : ℕ) → List (Row n) → Bool × ℕ
  | 0,rows => MachineTerminalElimination.infeasible 0 rows
  | n+1,rows =>
    let projected := projectWith arithmetic rows
    let result := infeasibleWith arithmetic n projected.1
    (result.1,projected.2+result.2)

theorem infeasibleWith_value (arithmetic : Arithmetic) (n : ℕ) (rows : List (Row n)) :
    (infeasibleWith arithmetic n rows).1 = (MeasuredBinaryElimination.solve n rows).1.isNone := by
  induction n with
  | zero => exact MachineTerminalElimination.infeasible_value 0 rows
  | succ n prior =>
    unfold infeasibleWith
    rw [prior,MeasuredBinaryElimination.solve_value,MeasuredBinaryElimination.solve_value,
      RationalFourierMotzkin.solve_step,projectWith_value,Option.isNone_map]

private theorem classify_sublists {n : ℕ} (rows : List (Row (n+1))) :
    let result := classify rows
    result.equal.Sublist rows ∧ result.lower.Sublist rows ∧ result.upper.Sublist rows := by
  induction rows with
  | nil => exact ⟨List.Sublist.slnil,List.Sublist.slnil,List.Sublist.slnil⟩
  | cons row rest prior =>
    obtain ⟨equal,lower,upper⟩ := prior
    dsimp only [classify]
    split
    · exact ⟨equal.cons row,lower.cons_cons row,upper.cons row⟩
    · split
      · exact ⟨equal.cons row,lower.cons row,upper.cons_cons row⟩
      · exact ⟨equal.cons_cons row,lower.cons row,upper.cons row⟩

private theorem classify_paid {n width : ℕ} (rows : List (Row (n+1))) (fits : ∀ r ∈ rows, r.Fits width) :
    (classify rows).work ≤ rows.length*(2*signBudget width+4) := by
  induction rows with
  | nil => simp [classify]
  | cons row rest prior =>
    let pivot := row.coeff.get 0
    have field := (fits row List.mem_cons_self).2 0
    have positive : (isNegative (negate pivot)).2 ≤ signBudget width :=
      MachineSignedRationalCompare.isNegative_paid _ field.1
    have negative : (isNegative pivot).2 ≤ signBudget width :=
      MachineSignedRationalCompare.isNegative_paid _ field.1
    have child := prior (fun r h => fits r (List.mem_cons_of_mem row h))
    dsimp only [classify]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    split
    · change (isNegative (negate pivot)).2+(classify rest).work+4 ≤ _
      omega
    · split <;>
      change (isNegative (negate pivot)).2+(isNegative pivot).2+(classify rest).work+4 ≤ _ <;> omega

private theorem fee_bound {α : Type} (rows : List α) (fee : α → ℕ) (cap : ℕ)
    (fits : ∀ r ∈ rows, fee r ≤ cap) : (rows.map fee).sum ≤ rows.length*cap := by
  induction rows with
  | nil => simp
  | cons r rest prior =>
    have first := fits r List.mem_cons_self
    have tail := prior (fun x h => fits x (List.mem_cons_of_mem r h))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem pair_count {α β γ : Type} (xs : List α) (ys : List β) (pair : α → β → γ) :
    (xs.flatMap fun x => ys.map (pair x)).length = xs.length*ys.length := by
  induction xs with
  | nil => simp
  | cons x rest prior =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,prior,Nat.add_mul,Nat.one_mul]
    exact Nat.add_comm ..

private def endpointWidth (width : ℕ) : ℕ := 3*width+2

def projectionWidth (width : ℕ) : ℕ := endpointWidth (endpointWidth width)

def projectionBudgetWith (arithmetic : Arithmetic) (dimension count width : ℕ) : ℕ :=
  count*(2*signBudget width+4)+count*((dimension+1)*arithmetic.stepBudget width)+
    count*((dimension+1)*arithmetic.stepBudget width)+count*count*((dimension+1)*arithmetic.stepBudget (endpointWidth width))

private theorem tail_fit {n width : ℕ} {r : Row (n+1)} (fit : r.Fits width) :
    (tailRow r).Fits (projectionWidth width) := by
  have grows : width ≤ projectionWidth width := by unfold projectionWidth endpointWidth; omega
  refine ⟨BinaryFractionalWalkBounds.stored_mono fit.1 grows,fun i => ?_⟩
  change StoredBounded ((Vector.ofFn (fun j : Fin n => r.coeff.get j.succ))[i.val]).fields _
  rw [Vector.getElem_ofFn]
  exact BinaryFractionalWalkBounds.stored_mono (fit.2 i.succ) grows

theorem projectWith_bounds (arithmetic : Arithmetic) {n width : ℕ} (rows : List (Row (n+1))) (fits : ∀ r ∈ rows, r.Fits width) :
    let projected := projectWith arithmetic rows
    projected.1.length ≤ rows.length+rows.length*rows.length ∧
    (∀ r ∈ projected.1, r.Fits (projectionWidth width)) ∧
    projected.2 ≤ projectionBudgetWith arithmetic n rows.length width := by
  let selected := classify rows
  let lowers := selected.lower.map arithmetic.endpoint
  let uppers := selected.upper.map arithmetic.endpoint
  let pairs := lowers.flatMap fun l => uppers.map fun u => arithmetic.difference u.1 l.1
  obtain ⟨equal,lower,upper⟩ := classify_sublists rows
  have lowEach (q) (h : q ∈ lowers) : q.1.Fits (endpointWidth width) ∧ q.2 ≤ (n+1)*arithmetic.stepBudget width := by
    obtain ⟨r,inside,rfl⟩ := List.mem_map.mp h
    exact arithmetic.endpoint_bounds (fits r (lower.subset inside))
  have highEach (q) (h : q ∈ uppers) : q.1.Fits (endpointWidth width) ∧ q.2 ≤ (n+1)*arithmetic.stepBudget width := by
    obtain ⟨r,inside,rfl⟩ := List.mem_map.mp h
    exact arithmetic.endpoint_bounds (fits r (upper.subset inside))
  have pairEach (q) (h : q ∈ pairs) : q.1.Fits (projectionWidth width) ∧
      q.2 ≤ (n+1)*arithmetic.stepBudget (endpointWidth width) := by
    obtain ⟨l,lo,inside⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hi,rfl⟩ := List.mem_map.mp inside
    exact arithmetic.difference_bounds (highEach u hi).1 (lowEach l lo).1
  have lowCount : lowers.length ≤ rows.length := by simpa only [lowers,List.length_map] using lower.length_le
  have highCount : uppers.length ≤ rows.length := by simpa only [uppers,List.length_map] using upper.length_le
  have pairsCount : pairs.length ≤ rows.length*rows.length := (pair_count ..).trans_le (Nat.mul_le_mul lowCount highCount)
  refine ⟨?_,?_,?_⟩
  · change (selected.equal.map tailRow ++ pairs.map Prod.fst).length ≤ _
    rw [List.length_append,List.length_map,List.length_map]
    exact Nat.add_le_add equal.length_le pairsCount
  · intro r present
    change r ∈ selected.equal.map tailRow ++ pairs.map Prod.fst at present
    rcases List.mem_append.mp present with keep | combined
    · obtain ⟨q,h,rfl⟩ := List.mem_map.mp keep
      exact tail_fit (fits q (equal.subset h))
    · obtain ⟨q,h,rfl⟩ := List.mem_map.mp combined
      exact (pairEach q h).1
  · have lowFee := (fee_bound lowers Prod.snd _ (fun q h => (lowEach q h).2)).trans
      (Nat.mul_le_mul_right ((n+1)*arithmetic.stepBudget width) lowCount)
    have highFee := (fee_bound uppers Prod.snd _ (fun q h => (highEach q h).2)).trans
      (Nat.mul_le_mul_right ((n+1)*arithmetic.stepBudget width) highCount)
    have bothFee := (fee_bound pairs Prod.snd _ (fun q h => (pairEach q h).2)).trans
      (Nat.mul_le_mul_right ((n+1)*arithmetic.stepBudget (endpointWidth width)) pairsCount)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (classify_paid rows fits) lowFee) highFee) bothFee

def budgetWith (arithmetic : Arithmetic) : ℕ → ℕ → ℕ → ℕ
  | 0,count,width => count*signBudget width
  | dimension+1,count,width =>
    projectionBudgetWith arithmetic dimension count width + budgetWith arithmetic dimension (count+count*count) (projectionWidth width)

private theorem budgetWith_mono_rows (arithmetic : Arithmetic) (dimension : ℕ) {count cap : ℕ} (fits : count ≤ cap) (width : ℕ) :
    budgetWith arithmetic dimension count width ≤ budgetWith arithmetic dimension cap width := by
  induction dimension generalizing count cap width with
  | zero => exact Nat.mul_le_mul_right _ fits
  | succ dimension previous =>
    have squared := Nat.mul_le_mul fits fits
    have inner := previous (Nat.add_le_add fits squared) (projectionWidth width)
    unfold budgetWith projectionBudgetWith
    gcongr

theorem infeasibleWith_paid (arithmetic : Arithmetic) (dimension : ℕ) {width : ℕ} (positive : 1 ≤ width)
    (rows : List (Row dimension)) (fits : ∀ r ∈ rows, r.Fits width) :
    (infeasibleWith arithmetic dimension rows).2 ≤ budgetWith arithmetic dimension rows.length width := by
  induction dimension generalizing width with
  | zero => exact MachineTerminalElimination.infeasible_paid 0 positive rows fits
  | succ dimension prior =>
    obtain ⟨count,fields,fee⟩ := projectWith_bounds arithmetic rows fits
    have widthPositive : 1 ≤ projectionWidth width := by unfold projectionWidth endpointWidth; omega
    have child := (prior widthPositive (projectWith arithmetic rows).1 fields).trans
      (budgetWith_mono_rows arithmetic dimension count (projectionWidth width))
    exact Nat.add_le_add fee child

abbrev project {n : ℕ} (rows : List (Row (n+1))) := projectWith recordedArithmetic rows
abbrev projectionBudget := projectionBudgetWith recordedArithmetic
abbrev infeasible := infeasibleWith recordedArithmetic
abbrev budget := budgetWith recordedArithmetic

theorem project_value {n : ℕ} (rows : List (Row (n+1))) :
    (project rows).1.map Row.decode = RationalFourierMotzkin.reduce (rows.map Row.decode) :=
  projectWith_value recordedArithmetic rows

theorem project_bounds {n width : ℕ} (rows : List (Row (n+1))) (fits : ∀ r ∈ rows, r.Fits width) :
    let projected := project rows
    projected.1.length ≤ rows.length+rows.length*rows.length ∧
    (∀ r ∈ projected.1, r.Fits (projectionWidth width)) ∧
    projected.2 ≤ projectionBudget n rows.length width :=
  projectWith_bounds recordedArithmetic rows fits

theorem infeasible_value (n : ℕ) (rows : List (Row n)) :
    (infeasible n rows).1 = (MeasuredBinaryElimination.solve n rows).1.isNone :=
  infeasibleWith_value recordedArithmetic n rows

theorem infeasible_paid (dimension : ℕ) {width : ℕ} (positive : 1 ≤ width)
    (rows : List (Row dimension)) (fits : ∀ r ∈ rows, r.Fits width) :
    (infeasible dimension rows).2 ≤ budget dimension rows.length width :=
  infeasibleWith_paid recordedArithmetic dimension positive rows fits

end DirectedFlowCutGap.MachinePivotElimination
