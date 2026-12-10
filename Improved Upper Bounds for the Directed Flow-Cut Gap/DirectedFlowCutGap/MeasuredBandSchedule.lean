import DirectedFlowCutGap.MeasuredClippedBreaks
import DirectedFlowCutGap.MeasuredBandSort
import DirectedFlowCutGap.AdjacentBandGaps
import DirectedFlowCutGap.MeasuredFloorQuotas
import Mathlib.Data.Fin.Embedding

/-! Build the same ordered shift schedule from the actual clipped coordinates.
The sort, adjacent gaps and quotas use their recorded binary routines. -/
namespace DirectedFlowCutGap.MeasuredBandSchedule

open scoped BigOperators
open BinaryArithmetic (Bits value value_lt)
open PotentialBandCut (breaks break_lt gapFrequency)

private theorem in_range {k : Nat} (period : Bits) (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period)
    (r : Nat) (listed : r ∈ (MeasuredClippedBreaks.points period coordinates).1) : r < value period := by
  have point := List.mem_toFinset.mpr listed
  rw [MeasuredClippedBreaks.points_value period coordinates clipped] at point
  exact break_lt positive point

private def indices {period : Nat} (values : List Nat) (small : ∀ v ∈ values, v < period) : List (Fin period) :=
  values.pmap (fun v hv => ⟨v,hv⟩) small

private theorem indices_values {period : Nat} (values : List Nat) (small : ∀ v ∈ values, v < period) :
    (indices values small).map (fun i => i.val) = values := by
  simp [indices,List.map_pmap]

private theorem indices_set {period : Nat} (values : List Nat) (small : ∀ v ∈ values, v < period) :
    (indices values small).toFinset.map Fin.valEmbedding = values.toFinset := by
  ext v
  rw [Finset.mem_map]
  have projection := indices_values values small
  constructor
  · rintro ⟨a,included,rfl⟩
    apply List.mem_toFinset.mpr
    rw [← projection]
    exact List.mem_map_of_mem (List.mem_toFinset.mp included)
  · intro included
    have mapped : v ∈ (indices values small).map Fin.val := by
      rw [projection]
      exact List.mem_toFinset.mp included
    obtain ⟨a,present,same⟩ := List.mem_map.mp mapped
    exact ⟨a,List.mem_toFinset.mpr present,same⟩

private def sorted {k : Nat} (period : Bits) (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period) :
    List Nat × Nat :=
  let raw := MeasuredClippedBreaks.points period coordinates
  let ranked := indices raw.1 (in_range period coordinates positive clipped)
  let ordered := MeasuredBandSort.uniqueSorted ranked
  (ordered.1.map Fin.val,raw.2+ordered.2+raw.1.length+ordered.1.length+4)

private theorem sorted_value {k : Nat} (period : Bits) (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period) :
    (sorted period coordinates positive clipped).1 = (breaks coordinates (value period)).sort := by
  let points := (MeasuredClippedBreaks.points period coordinates).1
  let ranked := indices points (in_range period coordinates positive clipped)
  change (MeasuredBandSort.uniqueSorted ranked).1.map Fin.val = _
  rw [MeasuredBandSort.uniqueSorted_value]
  have order : ∀ a ∈ ranked.toFinset, ∀ b ∈ ranked.toFinset,
      a ≤ b ↔ Fin.valEmbedding a ≤ Fin.valEmbedding b := by
    intros
    rfl
  have mapped := Finset.map_sort Fin.valEmbedding ranked.toFinset (· ≤ ·) (· ≤ ·) order
  change List.map Fin.val ranked.toFinset.sort = _ at mapped
  rw [indices_set points,MeasuredClippedBreaks.points_value period coordinates clipped] at mapped
  exact mapped

private def allocations (support period : Nat) (weights : List (Nat × Nat)) : List (Nat × Nat) × Nat :=
  let calls := weights.map fun bucket => (bucket.1,MeasuredFloorQuotas.quota support period bucket.2)
  (calls.map (fun r => (r.1,r.2.1)),(calls.map (fun r => r.2.2+4)).sum+1)

private def expanded {k : Nat} (chooseSlots : List Nat → Nat) (period : Bits) (periodValue : Nat)
    (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period) :
    List Nat × Nat :=
  let support := sorted period coordinates positive clipped
  let masses := AdjacentBandGaps.scan periodValue support.1
  let counts := allocations (chooseSlots support.1) periodValue masses.1
  let shifts := counts.1.flatMap (fun row => List.replicate row.2 row.1)
  (shifts,support.2+masses.2+counts.2+shifts.length+8)

def schedule {k : Nat} (period : Bits) (periodValue : Nat) (_matches : periodValue = value period)
    (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period) :
    List Nat × Nat :=
  expanded List.length period periodValue coordinates positive clipped

def fixed {k : Nat} (period : Bits) (periodValue : Nat) (_matches : periodValue = value period)
    (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period) :
    List Nat × Nat :=
  let expandedShifts := expanded (fun _ => k+1) period periodValue coordinates positive clipped
  let shifts := expandedShifts.1.take (k+1)
  (shifts,expandedShifts.2+shifts.length+1)

private theorem expanded_value {k : Nat} (chooseSlots : List Nat → Nat)
    (period : Bits) (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period) :
    (expanded chooseSlots period (value period) coordinates positive clipped).1 =
      let B := (breaks coordinates (value period)).sort
      B.flatMap fun r => List.replicate
        (FloorFrequencyFamily.quota (chooseSlots B) (value period)
          (gapFrequency coordinates (value period) r)) r := by
  simp only [expanded,sorted_value,AdjacentBandGaps.scan_value coordinates positive,
    allocations,List.map_map,Function.comp_def,MeasuredFloorQuotas.quota_value,List.flatMap_map]

theorem schedule_value {k : Nat} (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period) :
    (schedule period periodValue periodEq coordinates positive clipped).1 =
      FloorFrequencyFamily.family (breaks coordinates (value period)) (value period)
        (gapFrequency coordinates (value period)) := by
  subst periodValue
  simp only [schedule,expanded_value,FloorFrequencyFamily.family,Finset.length_sort]

theorem fixed_value {k : Nat} (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period) :
    (fixed period periodValue periodEq coordinates positive clipped).1 =
      FloorFrequencyFamily.fixed (breaks coordinates (value period)) (k+1) (value period)
        (gapFrequency coordinates (value period)) := by
  subst periodValue
  rw [fixed, expanded_value]
  rfl

private def sortedBudget (k width : Nat) : Nat :=
  k*MeasuredClippedBreaks.budget width+k+4+
    (RecordedSortLogBudget.budget (k+1) (MeasuredBandSort.comparisonBudget width)+
      (k+1)*(MeasuredPathMembership.vertexComparisonWork width+4)+5)+
    (k+1)+(k+1)+4

private theorem sorted_paid {k width : Nat} (period : Bits) (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period)
    (widthFit : period.length ≤ width) :
    (sorted period coordinates positive clipped).2 ≤ sortedBudget k width := by
  let raw := MeasuredClippedBreaks.points period coordinates
  let indexed := indices raw.1 (in_range period coordinates positive clipped)
  let ordered := MeasuredBandSort.uniqueSorted indexed
  have nRaw : raw.1.length ≤ k+1 := MeasuredClippedBreaks.points_length period coordinates
  have nIndexed : indexed.length ≤ k+1 := by simpa only [indexed,indices,List.length_pmap] using nRaw
  have nOrdered : ordered.1.length ≤ k+1 := by
    have same := congrArg List.length (sorted_value period coordinates positive clipped)
    change (ordered.1.map Fin.val).length = _ at same
    rw [List.length_map,Finset.length_sort] at same
    exact same.trans_le (PotentialBandCut.breaks_card coordinates _)
  have make := MeasuredClippedBreaks.points_paid period coordinates widthFit clipped
  have periodFit := (Nat.size_le.mpr (value_lt period)).trans widthFit
  have exactSort := MeasuredBandSort.uniqueSorted_paid indexed periodFit
  have cap : ordered.2 ≤ RecordedSortLogBudget.budget (k+1) (MeasuredBandSort.comparisonBudget width)+
      (k+1)*(MeasuredPathMembership.vertexComparisonWork width+4)+5 := by
    apply exactSort.trans
    unfold RecordedSortLogBudget.budget
    have size := Nat.size_le_size nIndexed
    gcongr
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add make cap) nRaw) nOrdered) 4

private theorem sum_cap {A : Type} (items : List A) (measure : A → Nat) {cap : Nat}
    (fits : ∀ a ∈ items, measure a ≤ cap) : (items.map measure).sum ≤ items.length*cap := by
  induction items with
  | nil => simp
  | cons a rest ih =>
    have first := fits a List.mem_cons_self
    have tail := ih (fun x h => fits x (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem allocations_paid {support period width : Nat} (weights : List (Nat × Nat))
    (supportFit : (2*support).size ≤ width) (periodFit : period.size ≤ width)
    (massFit : ∀ b ∈ weights, b.2.size ≤ width) :
    (allocations support period weights).2 ≤ weights.length*(MeasuredFloorQuotas.budget width+4)+1 := by
  have all := sum_cap weights (fun b => (MeasuredFloorQuotas.quota support period b.2).2+4) (cap:=MeasuredFloorQuotas.budget width+4)
    (fun b h => Nat.add_le_add_right (MeasuredFloorQuotas.quota_paid supportFit periodFit (massFit b h)) 4)
  simpa only [allocations,List.map_map,Function.comp_def] using Nat.add_le_add_right all 1

def budget (k width : Nat) : Nat :=
  sortedBudget k width + ((k+1)*(AdjacentBandGaps.gapBudget width+4)+1) +
    ((k+1)*(MeasuredFloorQuotas.budget (width+2*(k+1))+4)+1) + 2*(k+1)+8

theorem budget_mono {k l width limit : Nat} (count : k ≤ l) (fits : width ≤ limit) :
    budget k width ≤ budget l limit := by
  have logFits := Nat.size_le_size (Nat.add_le_add_right count 1)
  unfold budget sortedBudget RecordedSortLogBudget.budget MeasuredClippedBreaks.budget
    MeasuredBandSort.comparisonBudget MeasuredPathMembership.vertexComparisonWork
    AdjacentBandGaps.gapBudget MeasuredFloorQuotas.budget
  gcongr

private theorem expanded_paid {k width : Nat} (chooseSlots : List Nat → Nat) (period : Bits)
    (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period)
    (widthFit : period.length ≤ width)
    (slotsBound : chooseSlots (sorted period coordinates positive clipped).1 ≤ k+1) :
    (expanded chooseSlots period (value period) coordinates positive clipped).2 ≤ budget k width := by
  let B := breaks coordinates (value period)
  let support := sorted period coordinates positive clipped
  let masses := AdjacentBandGaps.scan (value period) support.1
  let counts := allocations (chooseSlots support.1) (value period) masses.1
  let shifts := counts.1.flatMap fun row => List.replicate row.2 row.1
  have sortedEq : support.1 = B.sort := sorted_value period coordinates positive clipped
  have supportSize : support.1.length ≤ k+1 := by
    rw [sortedEq,Finset.length_sort]
    exact PotentialBandCut.breaks_card coordinates _
  have within r (listed : r ∈ support.1) : r < value period := by
    rw [sortedEq] at listed
    exact break_lt positive ((Finset.mem_sort (· ≤ ·)).mp listed)
  have periodFit := (Nat.size_le.mpr (value_lt period)).trans widthFit
  have lists := sorted_paid period coordinates positive clipped widthFit
  have gaps : masses.2 ≤ (k+1)*(AdjacentBandGaps.gapBudget width+4)+1 := by
    exact (AdjacentBandGaps.scan_paid _ periodFit (fun r h => (within r h).le)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ supportSize) 1)
  have massesEq : masses.1 = B.sort.map (fun start => (start,gapFrequency coordinates (value period) start)) := by
    dsimp only [masses]
    rw [sortedEq,AdjacentBandGaps.scan_value coordinates positive]
  have massLen : masses.1.length ≤ k+1 := by
    rw [massesEq,List.length_map,← sortedEq]
    exact supportSize
  have slots : (2*chooseSlots support.1).size ≤ width+2*(k+1) :=
    (BinaryNaturalOperations.size_le_self _).trans ((Nat.mul_le_mul_left 2 slotsBound).trans (Nat.le_add_left _ _))
  have widthPlus : width ≤ width+2*(k+1) := Nat.le_add_right _ _
  have massFits (b : Nat × Nat) (listed : b ∈ masses.1) : b.2.size ≤ width+2*(k+1) := by
    rw [massesEq] at listed
    obtain ⟨start,mem,rfl⟩ := List.mem_map.mp listed
    rw [← sortedEq] at mem
    have lt := within start mem
    have periodMem : value period ∈ PotentialBandCut.nextCandidates coordinates (value period) start :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,lt⟩
    have step := (PotentialBandCut.nextBreak_spec (potential:=coordinates) lt).2 _ periodMem
    have bound := (Nat.sub_le _ start).trans step
    exact ((Nat.size_le_size bound).trans periodFit).trans widthPlus
  have quotas : counts.2 ≤ (k+1)*(MeasuredFloorQuotas.budget (width+2*(k+1))+4)+1 :=
    (allocations_paid masses.1 slots (periodFit.trans widthPlus) massFits).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ massLen) 1)
  have massTotal : (∑ r ∈ B, gapFrequency coordinates (value period) r) = value period :=
    (Finset.sum_congr rfl (fun _ active => PotentialBandCut.gap_frequency_eq positive active)).trans
      (PotentialBandCut.frequency_total coordinates (value period))
  have short : shifts.length ≤ 2*(k+1) := by
    change (expanded chooseSlots period (value period) coordinates positive clipped).1.length ≤ _
    rw [expanded_value]
    simp only [List.length_flatMap, List.length_replicate]
    let s := chooseSlots B.sort
    have count : (B.sort.map fun r => FloorFrequencyFamily.quota s (value period)
        (gapFrequency coordinates (value period) r)).sum =
        ∑ r ∈ B, FloorFrequencyFamily.quota s (value period) (gapFrequency coordinates (value period) r) := by
      let f r := FloorFrequencyFamily.quota s (value period) (gapFrequency coordinates (value period) r)
      have sortedMultiset : (↑(B.sort.map f) : Multiset Nat) = B.val.map f := by
        rw [← Multiset.map_coe, Finset.sort_eq]
      exact congrArg Multiset.sum sortedMultiset
    rw [count]
    have cap : value period *
        (∑ r ∈ B, FloorFrequencyFamily.quota s (value period) (gapFrequency coordinates (value period) r)) ≤
        value period * (2*s) := by
      calc
        _ = ∑ r ∈ B, value period * FloorFrequencyFamily.quota s (value period)
            (gapFrequency coordinates (value period) r) := Finset.mul_sum ..
        _ ≤ ∑ r ∈ B, (2*s) * gapFrequency coordinates (value period) r :=
          Finset.sum_le_sum (fun r _ => by
            rw [Nat.mul_comm (value period)]
            exact Nat.div_mul_le_self _ _)
        _ = (2*s) * (∑ r ∈ B, gapFrequency coordinates (value period) r) := (Finset.mul_sum ..).symm
        _ = _ := by rw [massTotal, Nat.mul_comm]
    have fits : s ≤ k+1 := by
      dsimp only [s]
      rw [← sortedEq]
      exact slotsBound
    exact (Nat.le_of_mul_le_mul_left cap positive).trans (Nat.mul_le_mul_left 2 fits)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add lists gaps) quotas) short) 8

theorem schedule_paid {k width : Nat} (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period)
    (widthFit : period.length ≤ width) :
    (schedule period periodValue periodEq coordinates positive clipped).2 ≤ budget k width := by
  subst periodValue
  apply expanded_paid List.length period coordinates positive clipped widthFit
  rw [sorted_value, Finset.length_sort]
  exact PotentialBandCut.breaks_card coordinates _

theorem fixed_paid {k width : Nat} (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period)
    (widthFit : period.length ≤ width) :
    (fixed period periodValue periodEq coordinates positive clipped).2 ≤ budget k width+(k+1)+1 := by
  subst periodValue
  have initial := expanded_paid (fun _ => k+1) period coordinates positive clipped widthFit (Nat.le_refl _)
  have take := List.length_take_le (k+1)
    (expanded (fun _ => k+1) period (value period) coordinates positive clipped).1
  exact Nat.add_le_add_right (Nat.add_le_add initial take) 1

end DirectedFlowCutGap.MeasuredBandSchedule
