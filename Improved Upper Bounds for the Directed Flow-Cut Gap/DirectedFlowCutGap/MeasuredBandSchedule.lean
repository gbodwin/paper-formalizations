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

def schedule {k : Nat} (period : Bits) (periodValue : Nat) (_matches : periodValue = value period)
    (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period) :
    List Nat × Nat :=
  let support := sorted period coordinates positive clipped
  let masses := AdjacentBandGaps.scan periodValue support.1
  let counts := allocations support.1.length periodValue masses.1
  let shifts := counts.1.flatMap (fun row => List.replicate row.2 row.1)
  (shifts,support.2+masses.2+counts.2+shifts.length+8)

theorem schedule_value {k : Nat} (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period) :
    (schedule period periodValue periodEq coordinates positive clipped).1 =
      FloorFrequencyFamily.family (breaks coordinates (value period)) (value period)
        (gapFrequency coordinates (value period)) := by
  subst periodValue
  simp only [schedule,sorted_value,AdjacentBandGaps.scan_value coordinates positive,
    allocations,List.map_map,Function.comp_def,MeasuredFloorQuotas.quota_value,
    List.flatMap_map,FloorFrequencyFamily.family,Finset.length_sort]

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

theorem schedule_paid {k width : Nat} (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (coordinates : Fin k → Nat)
    (positive : 0 < value period) (clipped : ∀ i, coordinates i ≤ value period)
    (widthFit : period.length ≤ width) :
    (schedule period periodValue periodEq coordinates positive clipped).2 ≤ budget k width := by
  subst periodValue
  let B := breaks coordinates (value period)
  let support := sorted period coordinates positive clipped
  let masses := AdjacentBandGaps.scan (value period) support.1
  let counts := allocations support.1.length (value period) masses.1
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
  have slots : (2*support.1.length).size ≤ width+2*(k+1) :=
    (BinaryNaturalOperations.size_le_self _).trans ((Nat.mul_le_mul_left 2 supportSize).trans (Nat.le_add_left _ _))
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
    change (schedule period (value period) rfl coordinates positive clipped).1.length ≤ _
    rw [schedule_value]
    exact (FloorFrequencyFamily.horizon B _ positive massTotal).2.trans
      (Nat.mul_le_mul_left 2 (PotentialBandCut.breaks_card coordinates _))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add lists gaps) quotas) short) 8

end DirectedFlowCutGap.MeasuredBandSchedule
