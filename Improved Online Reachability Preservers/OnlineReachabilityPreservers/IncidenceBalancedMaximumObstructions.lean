import OnlineReachabilityPreservers.IncidenceInsertionObstructions

/-! Stable insertion obstructions at maxima minimizing squared row lengths. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The sum of squared row lengths, used to select among equal-mass families. -/
def rowLengthEnergy {I V : Type*} [Fintype I] (rows : I → List V) : ℕ :=
  ∑ j, (rows j).length^2

private theorem rowLengthEnergy_single_change {I V : Type*} [Fintype I] [DecidableEq I]
    {rows updated : I → List V} (i : I) (same : ∀ j, j≠i → updated j=rows j) :
    rowLengthEnergy updated + (rows i).length^2 = rowLengthEnergy rows + (updated i).length^2 := by
  have old := sum_erase_add univ (fun j => (rows j).length^2) (mem_univ i)
  have new := sum_erase_add univ (fun j => (updated j).length^2) (mem_univ i)
  have balance : ∑ j ∈ univ.erase i, (updated j).length^2 = ∑ j ∈ univ.erase i, (rows j).length^2 := by
    apply sum_congr rfl
    intro j on
    rw [same j (mem_erase.mp on).1]
  rw [balance] at new
  unfold rowLengthEnergy
  omega

private theorem minimum_energy_at_fixed_mass {n p : ℕ}
    (base : Fin p → List (Fin n)) (simple : ∀ j, (base j).Nodup)
    (eligible : (Fin p → List (Fin n)) → Prop) (admissible : eligible base) :
    ∃ rows : Fin p → List (Fin n), (∀ j, (rows j).Nodup) ∧ eligible rows ∧
      (∑ j, (rows j).length) = (∑ j, (base j).length) ∧
      (∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → eligible other →
        (∑ j, (other j).length) = (∑ j, (rows j).length) → rowLengthEnergy rows ≤ rowLengthEnergy other) := by
  classical
  let Family := Fin p → {row : List (Fin n) // row.Nodup}
  let : Fintype Family := inferInstanceAs (Fintype (Fin p → {row : List (Fin n) // row.Nodup}))
  let lists (family : Family) (j : Fin p) := (family j).val
  let M := ∑ j, (base j).length
  let candidates := (univ : Finset Family).filter fun f => eligible (lists f) ∧ (∑ j, (lists f j).length)=M
  let entry : Family := fun j => ⟨base j,simple j⟩
  have available : entry ∈ candidates := mem_filter.mpr ⟨mem_univ _,admissible,rfl⟩
  obtain ⟨best,on,minimal⟩ := Finset.exists_min_image candidates (fun f => rowLengthEnergy (lists f)) ⟨entry,available⟩
  obtain ⟨chosen,eqMass⟩ := (mem_filter.mp on).2
  refine ⟨lists best,fun j => (best j).property,chosen,eqMass,?_⟩
  intro other simpleOther legal mass
  let f : Family := fun j => ⟨other j,simpleOther j⟩
  exact minimal f (mem_filter.mpr ⟨mem_univ _,legal,mass.trans eqMass⟩)

/-- For positive budgets a simple maximum can be chosen to minimize the
sum of squared row lengths among all admissible families of its mass. -/
theorem localOrderExtremal_minimum_rowLengthEnergy (n p k : ℕ) (half : Bool) (hn : 0<n) (hp : 0<p) :
    ∃ rows : Fin p → List (Fin n), (∀ j, (rows j).Nodup) ∧ localOrderAdmissible half k rows ∧
      (∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
        (∑ j, (other j).length) ≤ ∑ j, (rows j).length) ∧
      (∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
        (∑ j, (other j).length) = (∑ j, (rows j).length) → rowLengthEnergy rows ≤ rowLengthEnergy other) := by
  obtain ⟨base,simple,free,maximal,_,_⟩ := localOrderExtremal_isDense n p k half hn hp
  obtain ⟨rows,valid,legal,mass,least⟩ := minimum_energy_at_fixed_mass base simple _ free
  exact ⟨rows,valid,legal,fun other simpleOther allowed => (maximal other simpleOther allowed).trans_eq mass.symm,least⟩

/-- A feasible distinct nonempty maximum can also be chosen to minimize
the sum of squared row lengths among families with the same mass. -/
theorem localOrderDistinctExtremal_minimum_rowLengthEnergy {n p k : ℕ} (half : Bool) (hp : 0<p)
    (feasible : ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ localOrderAdmissible half k paths) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ j, rows j≠[] ∧ (rows j).Nodup) ∧ localOrderAdmissible half k rows ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other → (∀ j, other j≠[] ∧ (other j).Nodup) →
        localOrderAdmissible half k other → (∑ j, (other j).length) ≤ ∑ j, (rows j).length) ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other → (∀ j, other j≠[] ∧ (other j).Nodup) →
        localOrderAdmissible half k other → (∑ j, (other j).length) = (∑ j, (rows j).length) →
        rowLengthEnergy rows ≤ rowLengthEnergy other) := by
  obtain ⟨base,distinct,valid,free,maximal,_,_⟩ := localOrderDistinctExtremal_isDense half hp feasible
  let eligible (paths : Fin p → List (Fin n)) := Function.Injective paths ∧
    (∀ i, paths i ≠ []) ∧ localOrderAdmissible half k paths
  obtain ⟨rows,simple,⟨injective,nonempty,legal⟩,mass,least⟩ :=
    minimum_energy_at_fixed_mass base (fun j => (valid j).2) eligible ⟨distinct,fun j => (valid j).1,free⟩
  refine ⟨rows,injective,fun j => ⟨nonempty j,simple j⟩,legal,?_,?_⟩
  · exact fun other di ve le => (maximal other di ve le).trans_eq mass.symm
  · exact fun other di ve le => least other (fun j => (ve j).2) ⟨di,fun j => (ve j).1,le⟩

private theorem trim_row_sublist {n p : ℕ} {rows : Fin p → List (Fin n)} {j : Fin p}
    {shortened : List (Fin n)} (sub : shortened.Sublist (rows j)) :
    ∀ r, (Function.update rows j shortened r).Sublist (rows r) := by
  intro r
  by_cases eq : r=j
  · subst r
    simpa only [Function.update_self] using sub
  · rw [Function.update_of_ne eq]

private theorem trim_insert_balance {n p : ℕ} {rows : Fin p → List (Fin n)}
    (simple : ∀ j, (rows j).Nodup) (i j : Fin p) (gap : (rows i).length+1 < (rows j).length)
    (shortened : List (Fin n)) (sub : shortened.Sublist (rows j)) (oneLess : shortened.length+1=(rows j).length)
    (x : Fin n) (missing : x ∉ rows i) (t : ℕ) (originalFit : t ≤ (rows i).length) :
    let updated := insertIncidenceAt (Function.update rows j shortened) i x t
    (∀ r, (updated r).Nodup) ∧ (∑ r, (updated r).length) = (∑ r, (rows r).length) ∧
      rowLengthEnergy updated < rowLengthEnergy rows := by
  classical
  let trimmed := Function.update rows j shortened
  have distinct : i≠j := by intro eq; subst j; omega
  have trimSame {r} (off : r≠j) : trimmed r=rows r := Function.update_of_ne off _ _
  have trimAt : trimmed j=shortened := Function.update_self _ _ _
  have trimSub (r) : (trimmed r).Sublist (rows r) := trim_row_sublist sub r
  have trimSimple (r) : (trimmed r).Nodup := (trimSub r).nodup (simple r)
  have fit : t ≤ (trimmed i).length := (trimSame distinct).symm ▸ originalFit
  let updated := insertIncidenceAt trimmed i x t
  have updateSame {r} (off : r≠i) : updated r=trimmed r := Function.update_of_ne off _ _
  have updateAt : updated i=(trimmed i).insertIdx t x := Function.update_self _ _ _
  have oneMore : (updated i).length=(trimmed i).length+1 := by
    rw [updateAt,List.length_insertIdx_of_le_length fit]
  have revisedSimple (r) : (updated r).Nodup := by
    by_cases equal : r=i
    · subst r
      rw [updateAt]
      have stillMissing : x∉trimmed i := by rwa [trimSame distinct]
      exact (List.perm_insertIdx x (trimmed i) fit).nodup_iff.mpr (List.nodup_cons.mpr ⟨stillMissing,trimSimple i⟩)
    · rw [updateSame equal]
      exact trimSimple r
  have massTrim : ∑ r, (rows r).length = (∑ r, (trimmed r).length)+1 :=
    sum_row_lengths_of_single_increment j (fun r off => (trimSame off).symm) (by rw [trimAt]; exact oneLess.symm)
  have massUpdate : ∑ r, (updated r).length = (∑ r, (trimmed r).length)+1 :=
    sum_row_lengths_of_single_increment i (fun r => updateSame) oneMore
  have energyTrim := rowLengthEnergy_single_change j (fun r => trimSame (r := r))
  have energyUpdate := rowLengthEnergy_single_change i (fun r => updateSame (r := r))
  rw [trimAt,← oneLess] at energyTrim
  rw [oneMore,trimSame distinct] at energyUpdate
  have strict : ((rows i).length+1)^2+shortened.length^2 < (rows i).length^2+(shortened.length+1)^2 := by
    rw [← oneLess] at gap
    nlinarith only [gap]
  refine ⟨revisedSimple,massUpdate.trans massTrim.symm,?_⟩
  change rowLengthEnergy updated < rowLengthEnergy rows
  omega

private theorem no_balancing_insertion_of_minimum_rowLengthEnergy {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup)
    (minimal : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
      (∑ j, (other j).length) = (∑ j, (rows j).length) → rowLengthEnergy rows ≤ rowLengthEnergy other)
    (i j : Fin p) (gap : (rows i).length+1 < (rows j).length) (shortened : List (Fin n))
    (sub : shortened.Sublist (rows j)) (oneLess : shortened.length+1=(rows j).length)
    (x : Fin n) (missing : x ∉ rows i) :
    let trimmed := Function.update rows j shortened
    ¬ ∃ t ≤ (trimmed i).length, localOrderAdmissible half k (insertIncidenceAt trimmed i x t) := by
  let trimmed := Function.update rows j shortened
  change ¬ ∃ t ≤ (trimmed i).length, localOrderAdmissible half k (insertIncidenceAt trimmed i x t)
  rintro ⟨t,fit,legal⟩
  have distinct : i≠j := by intro eq; subst j; omega
  have same : trimmed i=rows i := Function.update_of_ne distinct _ _
  obtain ⟨simpleUpdated,mass,energy⟩ := trim_insert_balance simple i j gap shortened sub oneLess x missing t (same ▸ fit)
  exact energy.not_ge (minimal _ simpleUpdated legal mass)

private theorem conflicts_after_no_insertion {n p k : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
    (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (i j : Fin p) (distinct : i≠j) (shortened : List (Fin n)) (sub : shortened.Sublist (rows j))
    (x : Fin n) (missing : x ∉ rows i)
    (blocked : ¬ ∃ t ≤ (Function.update rows j shortened i).length,
      localOrderAdmissible half k (insertIncidenceAt (Function.update rows j shortened) i x t)) :
    let trimmed := Function.update rows j shortened
    ∃ u ∈ rows i, ∃ v ∈ rows i, forbiddenAddedComparison half k trimmed i x u ∧
      forbiddenAddedComparison half k trimmed i v x ∧ (rows i).idxOf v ≤ (rows i).idxOf u := by
  classical
  let trimmed := Function.update rows j shortened
  have same : trimmed i=rows i := Function.update_of_ne distinct _ _
  have trimSub (r) : (trimmed r).Sublist (rows r) := trim_row_sublist sub r
  have trimSimple (r) : (trimmed r).Nodup := (trimSub r).nodup (simple r)
  have trimFree := localOrderAdmissible_of_sublist simple trimSub free
  have trimmedMissing : x∉trimmed i := by rwa [same]
  rw [exists_admissible_insertion_iff trimSimple trimFree trimmedMissing] at blocked
  push Not at blocked
  obtain ⟨u,hu,v,hv,left,right,badOrder⟩ := blocked
  refine ⟨u,same ▸ hu,v,same ▸ hv,left,right,le_of_not_gt ?_⟩
  intro earlier
  apply badOrder
  refine ⟨hu,hv,?_⟩
  simpa only [same] using earlier

/-- At a minimum-square maximizer, deleting one incidence of a row at
least two longer than another row still leaves conflicting insertion
bounds for each missing label of the shorter row. -/
theorem minimum_rowLengthEnergy_conflicting_insertions_after_long_row_trim {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (minimal : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
      (∑ j, (other j).length) = (∑ j, (rows j).length) → rowLengthEnergy rows ≤ rowLengthEnergy other)
    (i j : Fin p) (gap : (rows i).length+1 < (rows j).length) (shortened : List (Fin n))
    (sub : shortened.Sublist (rows j)) (oneLess : shortened.length+1=(rows j).length)
    (x : Fin n) (missing : x ∉ rows i) :
    let trimmed := Function.update rows j shortened
    ∃ u ∈ rows i, ∃ v ∈ rows i, forbiddenAddedComparison half k trimmed i x u ∧
      forbiddenAddedComparison half k trimmed i v x ∧ (rows i).idxOf v ≤ (rows i).idxOf u := by
  have distinct : i≠j := by intro eq; subst j; omega
  exact conflicts_after_no_insertion simple free i j distinct shortened sub x missing
    (no_balancing_insertion_of_minimum_rowLengthEnergy simple minimal i j gap shortened sub oneLess x missing)
/-- The same conflicting insertion bounds hold at a minimum-square
literal maximizer through cutoff at least two. Both modified rows remain
nonempty and distinct if the insertion preserves bridge exclusion. -/
theorem literal_minimum_rowLengthEnergy_conflicting_insertions_after_long_row_trim {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (distinctRows : Function.Injective rows) (nonempty : ∀ j, rows j≠[]) (two : 2≤k)
    (minimal : ∀ other : Fin p → List (Fin n), Function.Injective other → (∀ j, other j≠[] ∧ (other j).Nodup) →
      localOrderAdmissible half k other → (∑ j, (other j).length) = (∑ j, (rows j).length) →
      rowLengthEnergy rows ≤ rowLengthEnergy other)
    (i j : Fin p) (gap : (rows i).length+1 < (rows j).length) (shortened : List (Fin n))
    (sub : shortened.Sublist (rows j)) (oneLess : shortened.length+1=(rows j).length)
    (x : Fin n) (missing : x ∉ rows i) :
    let trimmed := Function.update rows j shortened
    ∃ u ∈ rows i, ∃ v ∈ rows i, forbiddenAddedComparison half k trimmed i x u ∧
      forbiddenAddedComparison half k trimmed i v x ∧ (rows i).idxOf v ≤ (rows i).idxOf u := by
  have distinct : i≠j := by intro eq; subst j; omega
  apply conflicts_after_no_insertion simple free i j distinct shortened sub x missing
  let trimmed := Function.update rows j shortened
  change ¬ ∃ t ≤ (trimmed i).length, localOrderAdmissible half k (insertIncidenceAt trimmed i x t)
  rintro ⟨t,fit,legal⟩
  let updated := insertIncidenceAt trimmed i x t
  have trimSame {r} (off : r≠j) : trimmed r=rows r := Function.update_of_ne off _ _
  have trimAt : trimmed j=shortened := Function.update_self _ _ _
  have updatedSame {r} (off : r≠i) : updated r=trimmed r := Function.update_of_ne off _ _
  have trimSub (r) : (trimmed r).Sublist (rows r) := trim_row_sublist sub r
  have trimSimple (r) : (trimmed r).Nodup := (trimSub r).nodup (simple r)
  have before := localOrderAdmissible_of_sublist simple trimSub free
  obtain ⟨updatedSimple,mass,energy⟩ := trim_insert_balance simple i j gap shortened sub oneLess x missing t (trimSame distinct ▸ fit)
  have toHalf {paths : Fin p → List (Fin n)} (admissible : localOrderAdmissible half k paths) :
      HalfBridgeFree (Before paths) k := by
    cases half
    · exact BridgeFree.halfFree admissible
    · exact admissible
  have pos := List.length_pos_of_ne_nil (nonempty i)
  have trimLong : 2≤(trimmed j).length := by rw [trimAt]; omega
  have updateLong : 2≤(updated i).length := by
    have updateAt : updated i=(trimmed i).insertIdx t x := Function.update_self _ _ _
    rw [updateAt,List.length_insertIdx_of_le_length fit,trimSame distinct]
    omega
  have trimDistinct := distinct_of_single_row_change j distinctRows (fun _ => trimSame) (trimSimple j) trimLong two (toHalf before)
  have updatedDistinct := distinct_of_single_row_change i trimDistinct (fun _ => updatedSame) (updatedSimple i) updateLong two (toHalf legal)
  have updatedNonempty (r) : updated r≠[] := by
    by_cases a : r=i
    · subst r
      exact List.length_pos_iff.mp (by omega)
    by_cases b : r=j
    · subst r
      rw [updatedSame distinct.symm]
      exact List.length_pos_iff.mp (by omega)
    · rw [updatedSame a,trimSame b]
      exact nonempty r
  exact energy.not_ge (minimal updated updatedDistinct (fun r => ⟨updatedNonempty r,updatedSimple r⟩) legal mass)

end OnlineReachabilityPreservers
