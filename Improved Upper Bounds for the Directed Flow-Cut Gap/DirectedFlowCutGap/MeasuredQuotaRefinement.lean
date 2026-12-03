import DirectedFlowCutGap.MeasuredSignatureQuotaFamily
import DirectedFlowCutGap.MeasuredDistinctCutSupport
import DirectedFlowCutGap.CompactUniformSupport

/-! The measured floor quotas preserve the compact family's multiset, with
a potentially different order of equally weighted slots. -/
namespace DirectedFlowCutGap.MeasuredQuotaRefinement

theorem compact_flatMap {A : Type} [DecidableEq A] (xs : List A) :
    CompactUniformSupport.compact xs = xs.dedup.flatMap fun key =>
      List.replicate (FloorFrequencyFamily.quota xs.dedup.length xs.length (xs.count key)) key := by
  let support := xs.dedup
  change ((FloorFrequencyFamily.family (Finset.univ : Finset (Fin support.length)) xs.length
    (fun i => xs.count (support.get i))).map support.get) = _
  unfold FloorFrequencyFamily.family
  rw [Fin.sort_univ,Finset.card_univ,Fintype.card_fin,List.map_flatMap]
  simp only [List.map_replicate]
  let emit (key : A) := List.replicate (FloorFrequencyFamily.quota support.length xs.length (xs.count key)) key
  change (List.finRange support.length).flatMap (fun i => emit (support.get i)) = support.flatMap emit
  rw [← List.flatMap_map support.get emit (List.finRange support.length), List.map_get_finRange]

theorem compact_map_injective {A B : Type} [DecidableEq A] [DecidableEq B]
    (source : List A) (encode : A → B) (injective : Function.Injective encode) :
    CompactUniformSupport.compact (source.map encode) =
      (CompactUniformSupport.compact source).map encode := by
  simp only [compact_flatMap,List.dedup_map_of_injective injective,List.length_map,List.flatMap_map,
    List.map_flatMap,List.map_replicate,List.count_map_of_injective _ _ injective]

theorem run_perm {n : Nat} (source : List (List (Fin n))) :
    (MeasuredSignatureQuotaFamily.run source).1.Perm (CompactUniformSupport.compact source) := by
  have keys : source.eraseDups.Perm source.dedup :=
    (List.perm_ext_iff_of_nodup (MeasuredDistinctCutSupport.eraseDups_nodup source) (List.nodup_dedup source)).mpr
      (fun _ => List.mem_eraseDups.trans List.mem_dedup.symm)
  rw [MeasuredSignatureQuotaFamily.run_value,compact_flatMap,keys.length_eq]
  apply (List.Perm.flatMap_right
    (fun key => List.replicate (FloorFrequencyFamily.quota source.dedup.length source.length (source.count key)) key)
    keys).trans
  apply List.Perm.flatMap_left
  intro key _
  have occurrences :
      @List.count (List (Fin n)) List.instBEq key source =
      @List.count (List (Fin n)) instBEqOfDecidableEq key source := by
    rw [@List.count_eq_countP (List (Fin n)) List.instBEq key source,
      @List.count_eq_countP (List (Fin n)) instBEqOfDecidableEq key source]
    apply List.countP_congr
    intro value _
    change ((value == key) = true ↔ decide (value = key) = true)
    exact beq_iff_eq.trans ⟨decide_eq_true,of_decide_eq_true⟩
  rw [occurrences]

end DirectedFlowCutGap.MeasuredQuotaRefinement
