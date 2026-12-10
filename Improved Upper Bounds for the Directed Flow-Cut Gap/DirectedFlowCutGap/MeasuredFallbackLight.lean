import DirectedFlowCutGap.MeasuredUnitBudgetPreparation
import DirectedFlowCutGap.RationalOriginalEdgeFamily

/-! Scan the weight table once for an original-family cutoff. The same
reached comparisons determine the exclusion set and its stored mass. -/
namespace DirectedFlowCutGap.MeasuredFallbackLight

open scoped BigOperators NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalWeight)
open MeasuredUnitBudgetPreparation (arcFraction arcFraction_value arcFraction_stored)
open BinaryRational (Fraction StoredBounded decode)

private def cell {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) (e : Edge n) :=
  let arc := arcFraction A w e
  let compared := BinaryRational.le cutoff arc
  (e,(!compared.1,if compared.1 then BinaryRational.zero else arc),compared.2+1)

private theorem cell_light {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) (e : Edge n) :
    (cell A w cutoff e).2.1.1 = true ↔ originalWeight A w e < (decode cutoff).value := by
  simp only [cell,Bool.not_eq_true',Bool.eq_false_iff,BinaryRational.le_decode,ne_eq,
    RawNonnegativeRational.Code.le_eq_true,arcFraction_value,not_le]

private theorem cell_weight {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) (e : Edge n) :
    (decode (cell A w cutoff e).2.1.2).value =
      if originalWeight A w e < (decode cutoff).value then originalWeight A w e else 0 := by
  have check : (BinaryRational.le cutoff (arcFraction A w e)).1 = true ↔
      (decode cutoff).value ≤ originalWeight A w e := by
    rw [BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true,arcFraction_value]
  cases compared : (BinaryRational.le cutoff (arcFraction A w e)).1 with
  | false =>
    have less : originalWeight A w e < (decode cutoff).value := lt_of_not_ge (fun above => by
      have yes := check.mpr above
      rw [compared] at yes
      contradiction)
    simp only [cell,compared,Bool.false_eq_true,ite_false,arcFraction_value,less,ite_true]
  | true =>
    have less := not_lt_of_ge (check.mp compared)
    simp only [cell,compared,ite_true,less,ite_false,BinaryRational.decode_zero,RawNonnegativeRational.Code.value_zero]

def build {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) : Finset (Edge n) × Fraction × Nat :=
  let rows := (RetainedTapeInput.allPairs n).map (cell A w cutoff)
  let included := rows.filterMap (fun row => if row.2.1.1 then some row.1 else none)
  let summed := BinaryFractionalRows.sum (rows.map (fun row => row.2.1.2))
  (included.toFinset,summed.1,(rows.map Prod.snd |>.map Prod.snd).sum+summed.2)

theorem build_set {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) :
    (build A w cutoff).1 = Finset.univ.filter (fun e => originalWeight A w e < (decode cutoff).value) := by
  ext e
  simp only [build,List.mem_toFinset,List.mem_filterMap,List.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨row,⟨source,_,rfl⟩,retained⟩
    split at retained
    · cases retained
      exact (cell_light A w cutoff source).mp (by assumption)
    · contradiction
  · intro retained
    refine ⟨cell A w cutoff e,⟨e,by simp,rfl⟩,?_⟩
    change (if (cell A w cutoff e).2.1.1 = true then some e else none) = some e
    rw [ite_eq_left ((cell_light A w cutoff e).mpr retained)]

private theorem sum_value (xs : List Fraction) :
    (decode (BinaryFractionalRows.sum xs).1).value = (xs.map (fun x => (decode x).value)).sum := by
  induction xs with
  | nil => simp [BinaryFractionalRows.sum]
  | cons a tail ih =>
    simp only [BinaryFractionalRows.sum,List.map_cons,List.sum_cons,BinaryRational.add_decode,
      RawNonnegativeRational.Code.value_add]
    rw [ih]

theorem build_mass {n : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction) :
    (decode (build A w cutoff).2.1).value = ∑ e ∈ (build A w cutoff).1, originalWeight A w e := by
  rw [build_set,Finset.sum_filter]
  simp only [build,sum_value,List.map_map,Function.comp_def,cell_weight]
  rw [← List.sum_toFinset _ (RetainedTapeInput.allPairs_nodup n)]
  congr 1
  ext e
  simp

def budget (n width : Nat) : Nat := n*n*(2048*(width+1)^2+1)+BinaryFractionalRows.sumBound (n*n) width

theorem build_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (cutoff : Fraction)
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (cutoffFit : StoredBounded cutoff width) :
    StoredBounded (build A w cutoff).2.1 (n*n*(width+1)+1) ∧ (build A w cutoff).2.2 ≤ budget n width := by
  let pairs := RetainedTapeInput.allPairs n
  let rows := pairs.map (cell A w cutoff)
  let fields := rows.map (fun row => row.2.1.2)
  let fees := rows.map Prod.snd |>.map Prod.snd
  have count : pairs.length = n*n := by simp [pairs,RetainedTapeInput.allPairs]
  have fieldCount : fields.length = n*n := by simp [fields,rows,count]
  have each : ∀ x ∈ fields, StoredBounded x width := by
    intro x seen
    simp only [fields,rows,List.map_map,Function.comp_def,List.mem_map] at seen
    obtain ⟨e,_,rfl⟩ := seen
    dsimp only [cell]
    split
    · exact BinaryFractionalWalkBounds.stored_mono BinaryFractionalWalkBounds.zero_stored positive
    · exact arcFraction_stored A w e positive (fit e)
  have reached : ∀ x ∈ fees, x ≤ 2048*(width+1)^2+1 := by
    intro x seen
    simp only [fees,rows,List.map_map,Function.comp_def,List.mem_map] at seen
    obtain ⟨e,_,rfl⟩ := seen
    exact Nat.add_le_add_right (BinaryRational.le_charge cutoffFit (arcFraction_stored A w e positive (fit e))) 1
  have fee := List.sum_le_length_nsmul _ _ reached
  simp only [fees,rows,List.length_map,count,nsmul_eq_mul] at fee
  have mass := BinaryFractionalRows.sum_stored_bound fields width
    (fun x seen => BinaryFractionalRows.stored_raw_bound (each x seen))
  have paid := BinaryFractionalRows.sum_charge fields width each
  rw [fieldCount] at mass paid
  exact ⟨mass,Nat.add_le_add fee paid⟩

private def quarter : Fraction := ⟨[true],[false,false,true],by decide⟩

private theorem quarter_value : (decode quarter).value = (1/4 : ℚ≥0) := by rfl

private theorem quarter_fit : StoredBounded quarter 3 := by
  constructor <;> decide

/-- Select the same scale using a stored light-mass sum and binary test.
The alternative scale uses an adjacency count, charged per entry. -/
def choose {n : Nat} (A : Adjacency n) (w : Weights n) (factor cutoff : Fraction) : Nat × Nat :=
  let classified := build A w cutoff
  let scaled := BinaryRational.mul factor classified.2.1
  let small := BinaryRational.le scaled.1 quarter
  let work := classified.2.2+scaled.2+small.2+1
  if small.1 then (n,work) else (max 1 (RationalExactEdgeOracle.arcSet A).card,work+3*n*n+3)

theorem choose_value {n : Nat} (A : Adjacency n) (w : Weights n) (factor cutoff : Fraction)
    (exactCutoff : (decode cutoff).value = RationalOriginalEdgeFamily.floor n (decode factor).value) :
    (choose A w factor cutoff).1 = RationalOriginalEdgeFamily.chooseScale A w (decode factor).value := by
  have fits : (BinaryRational.le (BinaryRational.mul factor (build A w cutoff).2.1).1 quarter).1 = true ↔
      RationalOriginalEdgeFamily.lightMass A w (decode factor).value n ≤ 1/4 := by
    rw [BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true,BinaryRational.mul_decode,
      RawNonnegativeRational.Code.value_mul,quarter_value,build_mass,build_set,exactCutoff]
    rfl
  simp only [choose,RationalOriginalEdgeFamily.chooseScale,fits,apply_ite Prod.fst]

def chooseBudget (n width : Nat) : Nat :=
  let B := n*n*(width+1)+1+width+3
  budget n width + 2*(2048*(B+1)^2)+1+3*n*n+3

theorem choose_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (factor cutoff : Fraction)
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (factorFit : StoredBounded factor width) (cutoffFit : StoredBounded cutoff width) :
    (choose A w factor cutoff).2 ≤ chooseBudget n width := by
  let B := n*n*(width+1)+1+width+3
  let m := (build A w cutoff).2.1
  let scaled := BinaryRational.mul factor m
  obtain ⟨mass, paid⟩ := build_paid A w cutoff positive fit cutoffFit
  have widen := @BinaryFractionalWalkBounds.stored_mono
  have left : StoredBounded factor B := widen factorFit (by dsimp [B]; omega)
  have right : StoredBounded m B := widen mass (by dsimp [B]; omega)
  have product : StoredBounded scaled.1 B := widen (BinaryRational.mul_stored_bounded
    (BinaryFractionalRows.stored_raw_bound factorFit) (BinaryFractionalRows.stored_raw_bound mass)) (by dsimp [B]; omega)
  have mulCost : scaled.2 ≤ 2048*(B+1)^2 := BinaryRational.mul_charge left right
  have compareCost := BinaryRational.le_charge product (widen quarter_fit (show 3 ≤ B by dsimp [B]; omega))
  unfold choose
  dsimp only
  split <;> dsimp only
  · calc
      _ ≤ budget n width+2048*(B+1)^2+2048*(B+1)^2+1 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add paid mulCost) compareCost) 1
      _ ≤ chooseBudget n width := by unfold chooseBudget; dsimp [B]; omega
  · calc
      _ ≤ budget n width+2048*(B+1)^2+2048*(B+1)^2+1+3*n*n+3 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add paid mulCost) compareCost) 1) (3*n*n)) 3
      _ = chooseBudget n width := by unfold chooseBudget; dsimp [B]; omega

end DirectedFlowCutGap.MeasuredFallbackLight
