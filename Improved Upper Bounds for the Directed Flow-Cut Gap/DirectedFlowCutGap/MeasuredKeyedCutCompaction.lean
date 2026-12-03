import DirectedFlowCutGap.MeasuredDistinctCutSupport
import DirectedFlowCutGap.MeasuredQuotaRefinement

/-! Compact addressed cut masks using measured signature frequencies and
floor quotas. Unpacking canonical finite indices has a separate per-slot
layout charge. -/
namespace DirectedFlowCutGap.MeasuredKeyedCutCompaction

open MeasuredDistinctCutSupport (key key_injective key_nodup collect collect_value collectBudget collect_paid)

variable {n : Nat}

private def unpack (ids : List (Fin (n*n))) : Finset (Fin n × Fin n) :=
  (ids.map finProdFinEquiv.symm).toFinset

private theorem unpack_key (cut : Finset (Fin n × Fin n)) : unpack (key cut) = cut := by
  ext e
  simp only [unpack,List.mem_toFinset,List.mem_map,key,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨i,actual,rfl⟩
    exact actual
  · intro actual
    exact ⟨finProdFinEquiv e,by simpa only [Equiv.symm_apply_apply] using actual,Equiv.symm_apply_apply _ _⟩

private theorem packedDistinct (cuts : List (GroupedCutRows n))
    (ids : List (Fin (n*n))) (present : ids ∈ (MeasuredSignatureQuotaFamily.run (collect cuts).1).1) :
    ids.Nodup := by
  have raw : ids ∈ (collect cuts).1 := CompactUniformSupport.compact_member
    ((MeasuredQuotaRefinement.run_perm (collect cuts).1).mem_iff.mp present)
  rw [collect_value] at raw
  obtain ⟨cut,_,rfl⟩ := List.mem_map.mp raw
  exact key_nodup cut

private def rowsFrom (encoded : List (List (Fin (n*n)))) (valid : ∀ ids ∈ encoded, ids.Nodup) :
    List (GroupedCutRows n) :=
  encoded.attach.map fun ids => ⟨ids.val.map finProdFinEquiv.symm,
    (valid ids.val ids.property).map finProdFinEquiv.symm.injective⟩

private theorem rowsFrom_value (encoded : List (List (Fin (n*n))))
    (valid : ∀ ids ∈ encoded, ids.Nodup) :
    (rowsFrom encoded valid).map GroupedCutRows.edges = encoded.map unpack := by
  simp only [rowsFrom,List.map_map,Function.comp_def,GroupedCutRows.edges_toFinset]
  rw [List.map_subtype (g := unpack) (fun _ _ => rfl),List.unattach_attach]

private def unpackBudget (n : Nat) : Nat := 8*n*n+4

def run (cuts : List (GroupedCutRows n)) : List (GroupedCutRows n) × Nat :=
  let stored := collect cuts
  let chosen := MeasuredSignatureQuotaFamily.run stored.1
  (rowsFrom chosen.1 (packedDistinct cuts),
    stored.2+chosen.2+chosen.1.length*unpackBudget n+4)

theorem run_perm (cuts : List (GroupedCutRows n)) :
    ((run cuts).1.map GroupedCutRows.edges).Perm
      (CompactUniformSupport.compact (cuts.map GroupedCutRows.edges)) := by
  let source := cuts.map GroupedCutRows.edges
  let packed := (collect cuts).1
  have stored : packed = source.map key := collect_value cuts
  change ((rowsFrom (MeasuredSignatureQuotaFamily.run packed).1 (packedDistinct cuts)).map
    GroupedCutRows.edges).Perm (CompactUniformSupport.compact source)
  rw [rowsFrom_value]
  have compacted : (CompactUniformSupport.compact packed).map unpack =
      CompactUniformSupport.compact source := by
    rw [stored,MeasuredQuotaRefinement.compact_map_injective _ _ key_injective,List.map_map]
    have back : unpack ∘ key = (id : Finset (Fin n × Fin n) → Finset (Fin n × Fin n)) := funext unpack_key
    rw [back,List.map_id]
  have ordered := (MeasuredQuotaRefinement.run_perm packed).map unpack
  rw [compacted] at ordered
  exact ordered


def budget (n count width : Nat) : Nat :=
  collectBudget n count width+MeasuredSignatureQuotaFamily.budget (n*n) count (n*n)+
    2*count*unpackBudget n+4

theorem run_paid (cuts : List (GroupedCutRows n)) {width : Nat} (dimension : n.size ≤ width) :
    (run cuts).2 ≤ budget n cuts.length width := by
  let packed := (collect cuts).1
  have size : packed.length = cuts.length := by
    simp [packed,collect_value]
  have cap (ids : List (Fin (n*n))) (present : ids ∈ packed) : ids.length ≤ n*n := by
    change ids ∈ (collect cuts).1 at present
    rw [collect_value] at present
    obtain ⟨cut,_,rfl⟩ := List.mem_map.mp present
    unfold key
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have quotaFee := MeasuredSignatureQuotaFamily.run_paid packed cap
  rw [size] at quotaFee
  let compact := MeasuredSignatureQuotaFamily.run packed
  have len : compact.1.length ≤ 2*cuts.length := by
    rw [show compact.1.length = (CompactUniformSupport.compact packed).length from
      (MeasuredQuotaRefinement.run_perm packed).length_eq]
    by_cases positive : 0 < packed.length
    · apply (CompactUniformSupport.compact_horizon packed positive).2.trans
      rw [← size]
      exact Nat.mul_le_mul_left 2 ((List.dedup_sublist packed).length_le)
    · have empty : packed = [] := List.length_eq_zero_iff.mp (by omega)
      simp [empty,MeasuredQuotaRefinement.compact_flatMap]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (collect_paid cuts dimension) quotaFee)
    (Nat.mul_le_mul_right _ len)) 4

end DirectedFlowCutGap.MeasuredKeyedCutCompaction
