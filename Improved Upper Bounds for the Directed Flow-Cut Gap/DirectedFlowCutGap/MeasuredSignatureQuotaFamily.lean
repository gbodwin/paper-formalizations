import DirectedFlowCutGap.MeasuredFrequencyQuota
import DirectedFlowCutGap.MeasuredSupportMultiplicity

/-! Measured distinct-signature floor quotas. The retained key order is the
first occurrence order from the checked signature deduplicator. -/
namespace DirectedFlowCutGap.MeasuredSignatureQuotaFamily

open MeasuredThresholdSignatures (unique unique_value unique_paid length_eraseDups_le)

variable {n : Nat}

private def emit (source : List (List (Fin n))) (support : Nat) (key : List (Fin n)) :
    List (List (Fin n)) × Nat :=
  let hits := MeasuredSupportMultiplicity.run key source
  let copies := MeasuredFrequencyQuota.run support source.length hits.1
  (List.replicate copies.1 key,hits.2+copies.2+6*copies.1+4)

private theorem emit_value (source : List (List (Fin n))) (support : Nat) (key : List (Fin n)) :
    (emit source support key).1 =
      List.replicate (FloorFrequencyFamily.quota support source.length (source.count key)) key := by
  simp only [emit,MeasuredFrequencyQuota.run_value,MeasuredSupportMultiplicity.run_value]

private def emitBudget (n amount width : Nat) : Nat :=
  MeasuredSupportMultiplicity.budget n amount width+MeasuredFrequencyQuota.budget amount+12*amount+4

private theorem copies_le (support period count : Nat) (frequencies : count ≤ period) :
    FloorFrequencyFamily.quota support period count ≤ 2*support := by
  unfold FloorFrequencyFamily.quota
  apply Nat.div_le_of_le_mul
  exact (Nat.mul_le_mul_left (2*support) frequencies).trans_eq (Nat.mul_comm _ _)

private theorem emit_paid (source : List (List (Fin n))) {support width : Nat} (key : List (Fin n))
    (small : support ≤ source.length) (keyFit : key.length ≤ width)
    (widthFit : ∀ row ∈ source, row.length ≤ width) :
    (emit source support key).2 ≤ emitBudget n source.length width := by
  let hits := MeasuredSupportMultiplicity.run key source
  have countBound : source.count key ≤ source.length := List.count_le_length
  have hitsBound : hits.1 ≤ source.length := by simpa only [hits,MeasuredSupportMultiplicity.run_value] using countBound
  have sizes (a : Nat) (fit : a ≤ source.length) : a.size ≤ source.length :=
    (BinaryNaturalOperations.size_le_self a).trans fit
  have hitFee := MeasuredSupportMultiplicity.run_paid key source keyFit widthFit
  have quotaFee := MeasuredFrequencyQuota.run_paid (sizes _ small) (sizes _ le_rfl) (sizes _ hitsBound)
  have quotaBound : (MeasuredFrequencyQuota.run support source.length hits.1).1 ≤ 2*source.length := by
    rw [MeasuredFrequencyQuota.run_value]
    exact (copies_le _ _ _ hitsBound).trans (Nat.mul_le_mul_left _ small)
  change hits.2+(MeasuredFrequencyQuota.run support source.length hits.1).2+
    6*(MeasuredFrequencyQuota.run support source.length hits.1).1+4 ≤ _
  unfold emitBudget
  change hits.2 ≤ _ at hitFee
  omega

def run (source : List (List (Fin n))) : List (List (Fin n)) × Nat :=
  let support := unique source
  let picked := support.1.map (emit source support.1.length)
  ((picked.map Prod.fst).flatten,support.2+(picked.map Prod.snd).sum+6*source.length+4)

theorem run_value (source : List (List (Fin n))) :
    (run source).1 = source.eraseDups.flatMap fun key =>
      List.replicate (FloorFrequencyFamily.quota source.eraseDups.length source.length (source.count key)) key := by
  simp only [run,unique_value,List.map_map,Function.comp_def,emit_value,List.flatMap_def]

def budget (n amount width : Nat) : Nat :=
  MeasuredThresholdSignatures.budget n amount width+amount*emitBudget n amount width+6*amount+4

theorem run_paid (source : List (List (Fin n))) {width : Nat}
    (widthFit : ∀ row ∈ source, row.length ≤ width) :
    (run source).2 ≤ budget n source.length width := by
  let support := unique source
  have small : support.1.length ≤ source.length := by
    rw [show support.1 = source.eraseDups from unique_value source]
    exact length_eraseDups_le _
  let picked := support.1.map (emit source support.1.length)
  let fees := picked.map Prod.snd
  have each (fee : Nat) (present : fee ∈ fees) : fee ≤ emitBudget n source.length width := by
    obtain ⟨out,appeared,rfl⟩ := List.mem_map (f := Prod.snd) |>.mp present
    obtain ⟨key,member,same⟩ := List.mem_map (f := emit source support.1.length) |>.mp appeared
    rw [← same]
    have inSource : key ∈ source := List.mem_eraseDups.mp ((unique_value source) ▸ member)
    exact emit_paid source key small (widthFit key inSource) widthFit
  have number : fees.length ≤ source.length := by simpa [fees,picked] using small
  have paid := List.sum_le_length_nsmul fees _ each
  rw [nsmul_eq_mul] at paid
  have total := paid.trans (Nat.mul_le_mul_right _ number)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (unique_paid source widthFit) total) _) _

end DirectedFlowCutGap.MeasuredSignatureQuotaFamily
