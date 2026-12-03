import DirectedFlowCutGap.MeasuredCanonicalCompactionIO
import DirectedFlowCutGap.PhysicalCanonicalMask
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

private def writeRows (encoded : List (List (Fin (n*n)))) (valid : ∀ ids ∈ encoded, ids.Nodup) :
    List (GroupedCutRows n) × Nat :=
  let written := encoded.attach.map fun ids => MeasuredCanonicalCompactionIO.reconstruct ids.val
    (valid ids.val ids.property)
  (written.map Prod.fst,(written.map Prod.snd).sum+4*encoded.length+4)

private theorem writeRows_value (encoded : List (List (Fin (n*n)))) (valid : ∀ ids ∈ encoded, ids.Nodup) :
    (writeRows encoded valid).1 = rowsFrom encoded valid := by
  simp only [writeRows,rowsFrom,List.map_map,Function.comp_def]
  congr 1
  funext ids
  have arcs := MeasuredCanonicalCompactionIO.reconstruct_value ids.val (valid ids.val ids.property)
  cases observed : (MeasuredCanonicalCompactionIO.reconstruct ids.val (valid ids.val ids.property)).1 with
  | mk values own =>
    rw [observed] at arcs
    cases arcs
    rfl

private def writeBudget (n slots width : Nat) : Nat :=
  slots*(n*n*(MeasuredGridIndexSplit.budget width+4)+8)+4

private theorem writeRows_paid (encoded : List (List (Fin (n*n)))) (valid : ∀ ids ∈ encoded, ids.Nodup)
    {width : Nat} (dimension : n.size ≤ width) : (writeRows encoded valid).2 ≤ writeBudget n encoded.length width := by
  let written := encoded.attach.map fun ids => MeasuredCanonicalCompactionIO.reconstruct ids.val
    (valid ids.val ids.property)
  let fees := written.map Prod.snd
  have each (fee : Nat) (present : fee ∈ fees) : fee ≤ n*n*(MeasuredGridIndexSplit.budget width+4)+4 := by
    obtain ⟨value,found,rfl⟩ := List.mem_map (f := Prod.snd) |>.mp present
    obtain ⟨ids,_,seen⟩ := List.mem_map.mp found
    rw [← seen]
    have short : ids.val.length ≤ n*n := by
      rw [← List.toFinset_card_of_nodup (valid ids.val ids.property)]
      simpa using Finset.card_le_univ ids.val.toFinset
    exact (MeasuredCanonicalCompactionIO.reconstruct_paid ids.val (valid ids.val ids.property) dimension).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ short) 4)
  have count : fees.length = encoded.length := by simp [fees,written]
  have paid := List.sum_le_length_nsmul fees _ each
  rw [count,nsmul_eq_mul] at paid
  change fees.sum+4*encoded.length+4 ≤ _
  calc
    _ ≤ encoded.length*(n*n*(MeasuredGridIndexSplit.budget width+4)+4)+4*encoded.length+4 :=
      Nat.add_le_add_right (Nat.add_le_add_right paid _) _
    _ = _ := by unfold writeBudget; ring

private theorem chargedDistinct (cuts : List (GroupedCutRows n)) (ids : List (Fin (n*n)))
    (present : ids ∈ (MeasuredSignatureQuotaFamily.run (MeasuredCanonicalCompactionIO.collect cuts).1).1) :
    ids.Nodup := by
  rw [MeasuredCanonicalCompactionIO.collect_value] at present
  exact packedDistinct cuts ids present

def runCharged (cuts : List (GroupedCutRows n)) : List (GroupedCutRows n) × Nat :=
  let stored := MeasuredCanonicalCompactionIO.collect cuts
  let packed := MeasuredSignatureQuotaFamily.run stored.1
  let written := writeRows packed.1 (chargedDistinct cuts)
  (written.1,stored.2+packed.2+written.2+4)

private theorem rowsFrom_congr {a b : List (List (Fin (n*n)))} (same : a = b)
    (left : ∀ ids ∈ a, ids.Nodup) (right : ∀ ids ∈ b, ids.Nodup) :
    rowsFrom a left = rowsFrom b right := by
  subst b
  rfl

theorem runCharged_rows (cuts : List (GroupedCutRows n)) :
    (runCharged cuts).1 = (run cuts).1 := by
  let left := (MeasuredSignatureQuotaFamily.run (MeasuredCanonicalCompactionIO.collect cuts).1).1
  let right := (MeasuredSignatureQuotaFamily.run (collect cuts).1).1
  change (writeRows left (chargedDistinct cuts)).1 = rowsFrom right (packedDistinct cuts)
  rw [writeRows_value]
  have same : left = right := congrArg (fun keys => (MeasuredSignatureQuotaFamily.run keys).1)
    (MeasuredCanonicalCompactionIO.collect_value cuts)
  exact rowsFrom_congr same _ _

def chargedBudget (n count width : Nat) : Nat :=
  MeasuredCanonicalCompactionIO.collectBudget n count width+
    MeasuredSignatureQuotaFamily.budget (n*n) count (n*n)+writeBudget n (2*count) width+4

theorem runCharged_paid (cuts : List (GroupedCutRows n)) {width : Nat} (dimension : n.size ≤ width) :
    (runCharged cuts).2 ≤ chargedBudget n cuts.length width := by
  let keys := (MeasuredCanonicalCompactionIO.collect cuts).1
  have shape : keys = (cuts.map GroupedCutRows.edges).map key :=
    (MeasuredCanonicalCompactionIO.collect_value cuts).trans (collect_value cuts)
  have count : keys.length = cuts.length := by simp [shape]
  have cap (ids : List (Fin (n*n))) (present : ids ∈ keys) : ids.length ≤ n*n := by
    rw [shape] at present
    obtain ⟨cut,_,rfl⟩ := List.mem_map.mp present
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have measured := MeasuredSignatureQuotaFamily.run_paid keys cap
  rw [count] at measured
  let chosen := (MeasuredSignatureQuotaFamily.run keys).1
  have len : chosen.length ≤ 2*cuts.length := by
    rw [show chosen.length = (CompactUniformSupport.compact keys).length from
      (MeasuredQuotaRefinement.run_perm keys).length_eq]
    by_cases positive : 0 < keys.length
    · exact (CompactUniformSupport.compact_horizon keys positive).2.trans
        (Nat.mul_le_mul_left 2 ((List.dedup_sublist keys).length_le.trans_eq count))
    · have empty : keys = [] := List.length_eq_zero_iff.mp (by omega)
      simp [empty,MeasuredQuotaRefinement.compact_flatMap]
  have rebuilt := writeRows_paid chosen (chargedDistinct cuts) dimension
  have more : writeBudget n chosen.length width ≤ writeBudget n (2*cuts.length) width := by
    unfold writeBudget
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (MeasuredCanonicalCompactionIO.collect_paid cuts dimension) measured) (rebuilt.trans more)) 4

private theorem physicalDistinct (cuts : List (GroupedCutRows n)) (ids : List (Fin (n*n)))
    (present : ids ∈ (MeasuredSignatureQuotaFamily.run (PhysicalCanonicalMask.collect cuts).1).1) :
    ids.Nodup := by
  rw [PhysicalCanonicalMask.collect_value] at present
  exact packedDistinct cuts ids present

def runPhysical (cuts : List (GroupedCutRows n)) : List (GroupedCutRows n) × Nat :=
  let stored := PhysicalCanonicalMask.collect cuts
  let packed := MeasuredSignatureQuotaFamily.run stored.1
  let written := writeRows packed.1 (physicalDistinct cuts)
  (written.1,stored.2+packed.2+written.2+4)

theorem runPhysical_rows (cuts : List (GroupedCutRows n)) :
    (runPhysical cuts).1 = (run cuts).1 := by
  let left := (MeasuredSignatureQuotaFamily.run (PhysicalCanonicalMask.collect cuts).1).1
  let right := (MeasuredSignatureQuotaFamily.run (collect cuts).1).1
  change (writeRows left (physicalDistinct cuts)).1 = rowsFrom right (packedDistinct cuts)
  rw [writeRows_value]
  have same : left = right := congrArg (fun keys => (MeasuredSignatureQuotaFamily.run keys).1)
    (PhysicalCanonicalMask.collect_value cuts)
  exact rowsFrom_congr same _ _

def physicalBudget (n count width : Nat) : Nat :=
  PhysicalCanonicalMask.collectBudget n count+
    MeasuredSignatureQuotaFamily.budget (n*n) count (n*n)+writeBudget n (2*count) width+4

theorem runPhysical_paid (cuts : List (GroupedCutRows n)) {width : Nat} (dimension : n.size ≤ width) :
    (runPhysical cuts).2 ≤ physicalBudget n cuts.length width := by
  let keys := (PhysicalCanonicalMask.collect cuts).1
  have shape : keys = (cuts.map GroupedCutRows.edges).map key :=
    (PhysicalCanonicalMask.collect_value cuts).trans (collect_value cuts)
  have count : keys.length = cuts.length := by simp [shape]
  have cap (ids : List (Fin (n*n))) (present : ids ∈ keys) : ids.length ≤ n*n := by
    rw [shape] at present
    obtain ⟨cut,_,rfl⟩ := List.mem_map.mp present
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have measured := MeasuredSignatureQuotaFamily.run_paid keys cap
  rw [count] at measured
  let chosen := (MeasuredSignatureQuotaFamily.run keys).1
  have len : chosen.length ≤ 2*cuts.length := by
    rw [show chosen.length = (CompactUniformSupport.compact keys).length from
      (MeasuredQuotaRefinement.run_perm keys).length_eq]
    by_cases positive : 0 < keys.length
    · exact (CompactUniformSupport.compact_horizon keys positive).2.trans
        (Nat.mul_le_mul_left 2 ((List.dedup_sublist keys).length_le.trans_eq count))
    · have empty : keys = [] := List.length_eq_zero_iff.mp (by omega)
      simp [empty,MeasuredQuotaRefinement.compact_flatMap]
  have rebuilt := writeRows_paid chosen (physicalDistinct cuts) dimension
  have more : writeBudget n chosen.length width ≤ writeBudget n (2*cuts.length) width := by
    unfold writeBudget
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (PhysicalCanonicalMask.collect_paid cuts) measured) (rebuilt.trans more)) 4

end DirectedFlowCutGap.MeasuredKeyedCutCompaction
