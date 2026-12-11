import OnlineReachabilityPreservers.IncidenceBalancedMaximumObstructions
import OnlineReachabilityPreservers.IncidenceForbiddenComparisonWalks

/-! Degree balancing and short incidence cycles at a fixed row-length profile. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
local notation "Before" => SourceAudit.BeforeIn

/-- The vertex-degree square sum of an ordered row family. -/
def vertexDegreeEnergy {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (rows : I → List V) : ℕ :=
  ∑ v, (occurrences (fun i => (rows i).toFinset) v).card^2

private theorem vertexDegreeEnergy_decreases_of_one_replacement {n p : ℕ}
    {rows updated : Fin p → List (Fin n)} (i : Fin p) (x y : Fin n)
    (xOn : x∈rows i) (yOff : y∉rows i)
    (same : ∀ j, j≠i → updated j=rows j)
    (changed : ∀ z, z∈updated i ↔ z=y ∨ (z∈rows i ∧ z≠x))
    (gap : (occurrences (fun r => (rows r).toFinset) y).card+1 <
      (occurrences (fun r => (rows r).toFinset) x).card) : vertexDegreeEnergy updated < vertexDegreeEnergy rows := by
  classical
  let old (z : Fin n) := occurrences (fun r => (rows r).toFinset) z
  let new (z : Fin n) := occurrences (fun r => (updated r).toFinset) z
  have apart : x≠y := fun eq => yOff (eq ▸ xOn)
  have oldX : i ∈ old x := by simp [old,occurrences,xOn]
  have oldY : i ∉ old y := by simp [old,occurrences,yOff]
  have remove : new x = (old x).erase i := by
    ext r
    by_cases eq : r=i
    · subst r
      simp [new,occurrences,changed,apart]
    · simp [new,old,occurrences,same r eq,eq]
  have add : new y = insert i (old y) := by
    ext r
    by_cases eq : r=i
    · subst r
      simp [new,occurrences,changed]
    · simp [new,old,occurrences,same r eq,eq]
  have keep (z : Fin n) (zx : z≠x) (zy : z≠y) : new z = old z := by
    ext r
    by_cases eq : r=i
    · subst r
      simp [new,old,occurrences,changed,zx,zy]
    · simp [new,old,occurrences,same r eq]
  have dx : (new x).card+1=(old x).card := by rw [remove]; exact Finset.card_erase_add_one oldX
  have dy : (new y).card=(old y).card+1 := by rw [add,Finset.card_insert_of_notMem oldY]
  have others : ∑ z∈(univ.erase x).erase y, (new z).card^2 =
      ∑ z∈(univ.erase x).erase y, (old z).card^2 := by
    apply sum_congr rfl
    intro z on
    rw [keep z (mem_erase.mp (mem_erase.mp on).2).1 (mem_erase.mp on).1]
  have xUniv : x∈(univ : Finset (Fin n)) := mem_univ _
  have yRest : y∈(univ.erase x : Finset (Fin n)) := mem_erase.mpr ⟨apart.symm,mem_univ _⟩
  have ox := sum_erase_add univ (fun z => (old z).card^2) xUniv
  have oy := sum_erase_add (univ.erase x) (fun z => (old z).card^2) yRest
  have nx := sum_erase_add univ (fun z => (new z).card^2) xUniv
  have ny := sum_erase_add (univ.erase x) (fun z => (new z).card^2) yRest
  change (old y).card+1 < (old x).card at gap
  have lower : (new y).card^2 + (new x).card^2 < (old y).card^2 + (old x).card^2 := by
    rw [← dx] at gap
    rw [← dx,dy]
    nlinarith only [gap]
  rw [others] at ny
  change (∑ z, (new z).card^2) < ∑ z, (old z).card^2
  omega

private theorem changed_vertex_row_data {n p : ℕ} {rows : Fin p → List (Fin n)}
    (simple : ∀ r, (rows r).Nodup) (i : Fin p) (x y : Fin n) (xOn : x∈rows i) (yOff : y∉rows i)
    (t : ℕ) (fit : t≤((rows i).erase x).length) :
    let trimmed := Function.update rows i ((rows i).erase x)
    let updated := insertIncidenceAt trimmed i y t
    (∀ r, (updated r).Nodup) ∧ (∀ r, (updated r).length=(rows r).length) ∧
      (∀ r, r≠i → updated r=rows r) ∧ (∀ z, z∈updated i ↔ z=y ∨ (z∈rows i ∧ z≠x)) := by
  let trimmed := Function.update rows i ((rows i).erase x)
  let updated := insertIncidenceAt trimmed i y t
  have atI : updated i=((rows i).erase x).insertIdx t y := by simp [updated,trimmed,insertIncidenceAt]
  have same (r) (off : r≠i) : updated r=rows r := by
    simp [updated,trimmed,insertIncidenceAt,Function.update_of_ne off]
  have yFresh : y∉(rows i).erase x := fun on => yOff (List.erase_sublist.subset on)
  change (∀ r, (updated r).Nodup) ∧ (∀ r, (updated r).length=(rows r).length) ∧
    (∀ r, r≠i → updated r=rows r) ∧ (∀ z, z∈updated i ↔ z=y ∨ (z∈rows i ∧ z≠x))
  refine ⟨?_,?_,same,?_⟩
  · intro r
    by_cases eq : r=i
    · subst r
      rw [atI]
      exact (List.perm_insertIdx y ((rows i).erase x) fit).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨yFresh,List.erase_sublist.nodup (simple i)⟩)
    · rw [same r eq]
      exact simple r
  · intro r
    by_cases eq : r=i
    · subst r
      rw [atI,List.length_insertIdx_of_le_length fit,List.length_erase,ite_eq_left xOn]
      have pos := List.length_pos_of_mem xOn
      omega
    · rw [same r eq]
  · intro z
    rw [atI,List.mem_insertIdx fit,(simple i).mem_erase_iff,and_comm]

private theorem original_rows_contain_trimmed {n p : ℕ} {rows : Fin p → List (Fin n)}
    (i : Fin p) (x : Fin n) : ∀ r, (Function.update rows i ((rows i).erase x) r).Sublist (rows r) := by
  intro r
  by_cases eq : r=i
  · subst r
    simpa only [Function.update_self] using (List.erase_sublist : ((rows i).erase x).Sublist (rows i))
  · rw [Function.update_of_ne eq]

/-- At a degree-square minimizer with fixed row lengths, replacing the
higher-degree label of an incidence by a missing lower-degree label
cannot preserve bridge exclusion across a gap of at least two. -/
theorem minimum_vertexDegreeEnergy_no_balancing_insertion {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup)
    (minimal : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
      (∀ j, (other j).length=(rows j).length) → vertexDegreeEnergy rows ≤ vertexDegreeEnergy other)
    (i : Fin p) (x y : Fin n) (xOn : x∈rows i) (yOff : y∉rows i)
    (gap : (occurrences (fun r => (rows r).toFinset) y).card+1 <
      (occurrences (fun r => (rows r).toFinset) x).card) :
    let trimmed := Function.update rows i ((rows i).erase x)
    ¬ ∃ t ≤ (trimmed i).length, localOrderAdmissible half k (insertIncidenceAt trimmed i y t) := by
  let trimmed := Function.update rows i ((rows i).erase x)
  change ¬ ∃ t ≤ (trimmed i).length, localOrderAdmissible half k (insertIncidenceAt trimmed i y t)
  rintro ⟨t,fit,legal⟩
  rw [show trimmed i=(rows i).erase x from Function.update_self _ _ _] at fit
  obtain ⟨valid,width,same,changed⟩ := changed_vertex_row_data simple i x y xOn yOff t fit
  exact (vertexDegreeEnergy_decreases_of_one_replacement i x y xOn yOff same changed gap).not_ge
    (minimal _ valid legal width)

private theorem min_vertexDegreeEnergy_of_fixed_profile {n p : ℕ}
    (base : Fin p → List (Fin n)) (simple : ∀ j, (base j).Nodup)
    (eligible : (Fin p → List (Fin n)) → Prop) (available : eligible base) :
    ∃ rows : Fin p → List (Fin n), (∀ j, (rows j).Nodup) ∧ eligible rows ∧ (∀ j, (rows j).length=(base j).length) ∧
      (∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → eligible other →
        (∀ j, (other j).length=(rows j).length) → vertexDegreeEnergy rows ≤ vertexDegreeEnergy other) := by
  classical
  let Family := Fin p → {row : List (Fin n) // row.Nodup}
  let : Fintype Family := inferInstanceAs (Fintype (Fin p → {row : List (Fin n) // row.Nodup}))
  let lists (family : Family) (j : Fin p) := (family j).val
  let candidates := (univ : Finset Family).filter fun f => eligible (lists f) ∧
    (∀ j, (lists f j).length=(base j).length)
  let entry : Family := fun j => ⟨base j,simple j⟩
  have inside : entry ∈ candidates := mem_filter.mpr ⟨mem_univ _,available,fun _ => rfl⟩
  obtain ⟨best,on,minimal⟩ := Finset.exists_min_image candidates (fun f => vertexDegreeEnergy (lists f)) ⟨entry,inside⟩
  obtain ⟨legal,profile⟩ := (mem_filter.mp on).2
  refine ⟨lists best,fun j => (best j).property,legal,profile,?_⟩
  intro other simpleOther admissible lengths
  let f : Family := fun j => ⟨other j,simpleOther j⟩
  exact minimal f (mem_filter.mpr ⟨mem_univ _,admissible,fun j => (lengths j).trans (profile j)⟩)

/-- Every admissible indexed row-length profile has a representative
minimizing the vertex-degree square sum. -/
theorem localOrderAdmissible_min_vertexDegreeEnergy_of_profile {n p k : ℕ} {half : Bool}
    (base : Fin p → List (Fin n)) (simple : ∀ j, (base j).Nodup) (free : localOrderAdmissible half k base) :
    ∃ rows : Fin p → List (Fin n), (∀ j, (rows j).Nodup) ∧ localOrderAdmissible half k rows ∧
      (∀ j, (rows j).length=(base j).length) ∧
      (∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
        (∀ j, (other j).length=(rows j).length) → vertexDegreeEnergy rows ≤ vertexDegreeEnergy other) :=
  min_vertexDegreeEnergy_of_fixed_profile base simple (localOrderAdmissible half k) free

/-- A feasible distinct nonempty profile also has a vertex-degree-square
minimizing representative. The profile fixes the total incidence mass. -/
theorem localOrderDistinct_min_vertexDegreeEnergy_of_profile {n p k : ℕ} {half : Bool}
    (base : Fin p → List (Fin n)) (distinctRows : Function.Injective base)
    (valid : ∀ j, base j≠[] ∧ (base j).Nodup) (free : localOrderAdmissible half k base) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧ (∀ j, rows j≠[] ∧ (rows j).Nodup) ∧
      localOrderAdmissible half k rows ∧ (∀ j, (rows j).length=(base j).length) ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other → (∀ j, other j≠[] ∧ (other j).Nodup) →
        localOrderAdmissible half k other → (∀ j, (other j).length=(rows j).length) →
        vertexDegreeEnergy rows ≤ vertexDegreeEnergy other) := by
  let eligible (rows : Fin p → List (Fin n)) := Function.Injective rows ∧
    (∀ j, rows j≠[]) ∧ localOrderAdmissible half k rows
  obtain ⟨rows,simple,⟨distinct,nonempty,legal⟩,profile,minimal⟩ :=
    min_vertexDegreeEnergy_of_fixed_profile base (fun j => (valid j).2) eligible ⟨distinctRows,fun j => (valid j).1,free⟩
  refine ⟨rows,distinct,fun j => ⟨nonempty j,simple j⟩,legal,profile,?_⟩
  exact fun other di va le => minimal other (fun j => (va j).2) ⟨di,fun j => (va j).1,le⟩

/-- In a distinct nonempty minimizer, the same obstruction holds for a
row of length at least two and cutoff at least two. -/
theorem literal_minimum_vertexDegreeEnergy_no_balancing_insertion {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup)
    (distinctRows : Function.Injective rows) (nonempty : ∀ j, rows j≠[]) (two : 2≤k)
    (minimal : ∀ other : Fin p → List (Fin n), Function.Injective other → (∀ j, other j≠[] ∧ (other j).Nodup) →
      localOrderAdmissible half k other → (∀ j, (other j).length=(rows j).length) →
      vertexDegreeEnergy rows ≤ vertexDegreeEnergy other)
    (i : Fin p) (long : 2≤(rows i).length) (x y : Fin n) (xOn : x∈rows i) (yOff : y∉rows i)
    (gap : (occurrences (fun r => (rows r).toFinset) y).card+1 <
      (occurrences (fun r => (rows r).toFinset) x).card) :
    let trimmed := Function.update rows i ((rows i).erase x)
    ¬ ∃ t ≤ (trimmed i).length, localOrderAdmissible half k (insertIncidenceAt trimmed i y t) := by
  let trimmed := Function.update rows i ((rows i).erase x)
  change ¬ ∃ t ≤ (trimmed i).length, localOrderAdmissible half k (insertIncidenceAt trimmed i y t)
  rintro ⟨t,fit,legal⟩
  let updated := insertIncidenceAt trimmed i y t
  rw [show trimmed i=(rows i).erase x from Function.update_self _ _ _] at fit
  obtain ⟨valid,width,same,changed⟩ := changed_vertex_row_data simple i x y xOn yOff t fit
  have halfFree : HalfBridgeFree (Before updated) k := by
    cases half
    · exact BridgeFree.halfFree legal
    · exact legal
  have updatedLong : 2≤(updated i).length := by simpa only [updated,trimmed,width] using long
  have injective := distinct_of_single_row_change i distinctRows same (valid i) updatedLong two halfFree
  have updatedNonempty (j) : updated j≠[] :=
    List.length_pos_iff.mp (by simpa only [updated,trimmed,width] using List.length_pos_of_ne_nil (nonempty j))
  exact (vertexDegreeEnergy_decreases_of_one_replacement i x y xOn yOff same changed gap).not_ge
    (minimal updated injective (fun j => ⟨updatedNonempty j,valid j⟩) legal width)

private theorem degree_balance_short_route_of_no_insertion {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (i : Fin p) (x y : Fin n) (yOff : y∉rows i)
    (blocked : ¬ ∃ t≤(Function.update rows i ((rows i).erase x) i).length,
      localOrderAdmissible half k (insertIncidenceAt (Function.update rows i ((rows i).erase x)) i y t)) :
    ∃ w : (pathIncidenceGraph rows).Walk (.inl i) (.inr y),
      w.length+1≤2*k ∧ s(Sum.inl i,Sum.inr x)∉w.edges := by
  classical
  let trimmed := Function.update rows i ((rows i).erase x)
  have sub : ∀ j, (trimmed j).Sublist (rows j) := original_rows_contain_trimmed i x
  have trimSimple (j) : (trimmed j).Nodup := (sub j).nodup (simple j)
  have trimFree := localOrderAdmissible_of_sublist simple sub free
  have missing : y∉trimmed i := fun on => yOff ((sub i).subset on)
  change ¬ ∃ t≤(trimmed i).length, localOrderAdmissible half k (insertIncidenceAt trimmed i y t) at blocked
  rw [exists_admissible_insertion_iff trimSimple trimFree missing] at blocked
  push Not at blocked
  obtain ⟨u,uOn,_,_,forbidden,_,_⟩ := blocked
  have originalForbidden : forbiddenAddedComparison half k rows i y u := by
    obtain ⟨d,fits,b,mode⟩ := forbidden
    let lifted := b.mapPaths id Function.injective_id
      (after := fun j a c => Before rows j a c ∨ (j=i ∧ a=y ∧ c=u)) (fun j _ _ comparison => by
        obtain old | extra := comparison
        · exact Or.inl (listBefore_of_sublist (simple j) (sub j) old)
        · exact Or.inr extra)
    exact ⟨d,fits,lifted,mode⟩
  have different : y ≠ u := fun eq => missing (eq.symm ▸ uOn)
  obtain ⟨path,short,avoidsRow⟩ :=
    forbiddenAddedComparison_exists_short_other_row_walk free different originalForbidden
  have edge : (pathIncidenceGraph rows).Adj (.inl i) (.inr u) := (sub i).subset uOn
  have apart : u≠x := by
    have native : u∈(rows i).erase x := by simpa only [trimmed,Function.update_self] using uOn
    exact ((simple i).mem_erase_iff.mp native).1
  let w := SimpleGraph.Walk.cons edge path.reverse
  refine ⟨w,by simpa only [w,SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_reverse,Nat.add_assoc] using short,?_⟩
  intro member
  simp only [w,SimpleGraph.Walk.edges_cons,List.mem_cons,SimpleGraph.Walk.edges_reverse,List.mem_reverse] at member
  rcases member with equal | tail
  · rcases Sym2.eq_iff.mp equal with ⟨_,labels⟩ | ⟨impossible,_⟩
    · exact apart (Sum.inr.inj labels.symm)
    · cases impossible
  · exact avoidsRow (path.fst_mem_support_of_mem_edges tail)

private theorem short_cycle_of_avoiding_walk {V : Type*} {G : SimpleGraph V} {a b : V}
    (edge : G.Adj a b) (p : G.Walk a b) (avoids : s(a,b)∉p.edges) :
    ∃ c : G.Walk a a, c.IsCycle ∧ s(a,b)∈c.edges ∧ c.length≤p.length+1 := by
  classical
  let cycle := SimpleGraph.Walk.cons edge p.reverse.bypass
  refine ⟨cycle,?_,by simp [cycle],?_⟩
  · exact (SimpleGraph.Walk.cons_isCycle_iff p.reverse.bypass edge).mpr
      ⟨p.reverse.bypass_isPath,fun mem => avoids (by
        simpa only [Walk.edges_reverse, List.mem_reverse] using p.reverse.edges_bypass_subset_edges mem)⟩
  · simpa only [cycle,SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_reverse] using
      Nat.add_le_add_right p.reverse.length_bypass_le_length 1

private theorem degree_balance_one_of_two_edges_on_short_cycle {n p k : ℕ} {rows : Fin p → List (Fin n)}
    {i j : Fin p} (different : i≠j) {x y : Fin n} (first : x∈rows i) (second : x∈rows j)
    {a : (pathIncidenceGraph rows).Walk (.inl i) (.inr y)} {b : (pathIncidenceGraph rows).Walk (.inl j) (.inr y)}
    (asize : a.length+1≤2*k) (bsize : b.length+1≤2*k)
    (aSafe : s(Sum.inl i,Sum.inr x)∉a.edges) (bSafe : s(Sum.inl j,Sum.inr x)∉b.edges) :
    (∃ c : (pathIncidenceGraph rows).Walk (.inl i) (.inl i),
      c.IsCycle ∧ s(Sum.inl i,Sum.inr x)∈c.edges ∧ c.length≤4*k) ∨
    (∃ c : (pathIncidenceGraph rows).Walk (.inl j) (.inl j),
      c.IsCycle ∧ s(Sum.inl j,Sum.inr x)∈c.edges ∧ c.length≤4*k) := by
  classical
  have edgeI : (pathIncidenceGraph rows).Adj (.inl i) (.inr x) := first
  have edgeJ : (pathIncidenceGraph rows).Adj (.inl j) (.inr x) := second
  by_cases bCross : s(Sum.inl i,Sum.inr x)∈b.edges
  · let seen := b.snd_mem_support_of_mem_edges bCross
    let segment := b.takeUntil (.inr x) seen
    obtain ⟨c,cyclic,on,len⟩ := short_cycle_of_avoiding_walk edgeJ segment
      (fun mem => bSafe (b.edges_takeUntil_subset_edges seen mem))
    have short : segment.length≤b.length := b.length_takeUntil_le_length seen
    exact Or.inr ⟨c,cyclic,on,by omega⟩
  let answer := a.append (b.reverse.append (SimpleGraph.Walk.cons edgeJ SimpleGraph.Walk.nil))
  have safe : s(Sum.inl i,Sum.inr x)∉answer.edges := by
    intro mem
    simp only [answer,SimpleGraph.Walk.edges_append,SimpleGraph.Walk.edges_reverse,SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil,List.mem_append,List.mem_reverse,List.mem_singleton] at mem
    rcases mem with amem | bmem | equal
    · exact aSafe amem
    · exact bCross bmem
    · rcases Sym2.eq_iff.mp equal with ⟨eq,_⟩ | ⟨impossible,_⟩
      · exact different (Sum.inl.inj eq)
      · cases impossible
  obtain ⟨c,cycle,on,len⟩ := short_cycle_of_avoiding_walk edgeI answer safe
  simp only [answer,SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse,
    SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil] at len
  exact Or.inl ⟨c,cycle,on,by omega⟩


/-- Among two rows incident to the higher-degree label and missing the
lower-degree label, at least one corresponding incidence belongs to a
cycle of length at most four times the cutoff. -/
theorem minimum_vertexDegreeEnergy_one_of_two_incident_edges_on_short_cycle {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (minimal : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
      (∀ j, (other j).length=(rows j).length) → vertexDegreeEnergy rows ≤ vertexDegreeEnergy other)
    {i j : Fin p} (different : i≠j) (x y : Fin n) (first : x∈rows i) (second : x∈rows j)
    (missingI : y∉rows i) (missingJ : y∉rows j)
    (gap : (occurrences (fun r => (rows r).toFinset) y).card+1 <
      (occurrences (fun r => (rows r).toFinset) x).card) :
    (∃ c : (pathIncidenceGraph rows).Walk (.inl i) (.inl i),
      c.IsCycle ∧ s(Sum.inl i,Sum.inr x)∈c.edges ∧ c.length≤4*k) ∨
    (∃ c : (pathIncidenceGraph rows).Walk (.inl j) (.inl j),
      c.IsCycle ∧ s(Sum.inl j,Sum.inr x)∈c.edges ∧ c.length≤4*k) := by
  obtain ⟨a,asize,aSafe⟩ := degree_balance_short_route_of_no_insertion simple free i x y missingI
    (minimum_vertexDegreeEnergy_no_balancing_insertion simple minimal i x y first missingI gap)
  obtain ⟨b,bsize,bSafe⟩ := degree_balance_short_route_of_no_insertion simple free j x y missingJ
    (minimum_vertexDegreeEnergy_no_balancing_insertion simple minimal j x y second missingJ gap)
  exact degree_balance_one_of_two_edges_on_short_cycle different first second (a := a) (b := b) asize bsize aSafe bSafe

/-- For distinct nonempty rows, the degree-balancing cycle conclusion
applies to two rows of length at least two at cutoff at least two. -/
theorem literal_minimum_vertexDegreeEnergy_one_of_two_incident_edges_on_short_cycle {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (distinctRows : Function.Injective rows) (nonempty : ∀ j, rows j≠[]) (two : 2≤k)
    (minimal : ∀ other : Fin p → List (Fin n), Function.Injective other → (∀ j, other j≠[] ∧ (other j).Nodup) →
      localOrderAdmissible half k other → (∀ j, (other j).length=(rows j).length) →
      vertexDegreeEnergy rows ≤ vertexDegreeEnergy other)
    {i j : Fin p} (different : i≠j) (longI : 2≤(rows i).length) (longJ : 2≤(rows j).length)
    (x y : Fin n) (first : x∈rows i) (second : x∈rows j)
    (missingI : y∉rows i) (missingJ : y∉rows j)
    (gap : (occurrences (fun r => (rows r).toFinset) y).card+1 <
      (occurrences (fun r => (rows r).toFinset) x).card) :
    (∃ c : (pathIncidenceGraph rows).Walk (.inl i) (.inl i),
      c.IsCycle ∧ s(Sum.inl i,Sum.inr x)∈c.edges ∧ c.length≤4*k) ∨
    (∃ c : (pathIncidenceGraph rows).Walk (.inl j) (.inl j),
      c.IsCycle ∧ s(Sum.inl j,Sum.inr x)∈c.edges ∧ c.length≤4*k) := by
  obtain ⟨a,asize,aSafe⟩ := degree_balance_short_route_of_no_insertion simple free i x y missingI
    (literal_minimum_vertexDegreeEnergy_no_balancing_insertion simple distinctRows nonempty two minimal
      i longI x y first missingI gap)
  obtain ⟨b,bsize,bSafe⟩ := degree_balance_short_route_of_no_insertion simple free j x y missingJ
    (literal_minimum_vertexDegreeEnergy_no_balancing_insertion simple distinctRows nonempty two minimal
      j longJ x y second missingJ gap)
  exact degree_balance_one_of_two_edges_on_short_cycle different first second (a := a) (b := b) asize bsize aSafe bSafe

private theorem literal_singleton_of_lower_degree {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (distinctRows : Function.Injective rows) (nonempty : ∀ j, rows j ≠ [])
    (minimal : ∀ other : Fin p → List (Fin n), Function.Injective other → (∀ j, other j ≠ [] ∧ (other j).Nodup) →
      localOrderAdmissible half k other → (∀ j, (other j).length = (rows j).length) →
      vertexDegreeEnergy rows ≤ vertexDegreeEnergy other)
    {i : Fin p} {x y : Fin n} (singleton : rows i = [x])
    (gap : (occurrences (fun r => (rows r).toFinset) y).card + 1 <
      (occurrences (fun r => (rows r).toFinset) x).card) : ∃ j, rows j = [y] := by
  by_contra! absent
  let updated := Function.update rows i [y]
  have own : updated i = [y] := Function.update_self _ _ _
  have same (j) (different : j ≠ i) : updated j = rows j := Function.update_of_ne different _ _
  have xOn : x ∈ rows i := by simp [singleton]
  have yOff : y ∉ rows i := by
    intro on
    have equal : y = x := by simpa [singleton] using on
    subst y
    omega
  have changed (z) : z ∈ updated i ↔ z = y ∨ (z ∈ rows i ∧ z ≠ x) := by simp [own,singleton]
  have injective : Function.Injective updated := by
    intro j r eq
    by_cases jOn : j = i
    · subst j
      by_contra distinct
      exact absent r ((same r (Ne.symm distinct)).symm.trans (eq.symm.trans own))
    by_cases rOn : r = i
    · subst r
      exact (absent j ((same j jOn).symm.trans (eq.trans own))).elim
    exact distinctRows ((same j jOn).symm.trans (eq.trans (same r rOn)))
  have valid (j) : updated j ≠ [] ∧ (updated j).Nodup := by
    by_cases eq : j = i
    · subst j
      simp [own]
    · rw [same j eq]
      exact ⟨nonempty j,simple j⟩
  have length (j) : (updated j).length = (rows j).length := by
    by_cases eq : j = i
    · subst j
      simp [own,singleton]
    · rw [same j eq]
  have legal : localOrderAdmissible half k updated := by
    apply (localOrderAdmissible_single_row_replacement_iff i free same).mpr
    intro u v compare
    have uEq : u = y := by simpa [own] using compare.1
    have vEq : v = y := by simpa [own] using compare.2.1
    exact (listBefore_ne compare (uEq.trans vEq.symm)).elim
  exact (vertexDegreeEnergy_decreases_of_one_replacement i x y xOn yOff same changed gap).not_ge
    (minimal updated injective valid legal length)

/-- Rows whose incidence at the given label lies on no cycle with at most
the given number of edges. -/
noncomputable def occurrencesOutsideShortCycles {n p : ℕ}
    (rows : Fin p → List (Fin n)) (x : Fin n) (bound : ℕ) : Finset (Fin p) := by
  classical
  exact (occurrences (fun r => (rows r).toFinset) x).filter fun i =>
    ¬ ∃ c : (pathIncidenceGraph rows).Walk (.inl i) (.inl i),
      c.IsCycle ∧ s(Sum.inl i,Sum.inr x) ∈ c.edges ∧ c.length ≤ bound

private theorem mem_occurrencesOutsideShortCycles {n p : ℕ} {rows : Fin p → List (Fin n)}
    {x : Fin n} {bound : ℕ} {i : Fin p} :
    i ∈ occurrencesOutsideShortCycles rows x bound ↔
      x ∈ rows i ∧ ¬ ∃ c : (pathIncidenceGraph rows).Walk (.inl i) (.inl i),
        c.IsCycle ∧ s(Sum.inl i,Sum.inr x) ∈ c.edges ∧ c.length ≤ bound := by
  classical
  simp [occurrencesOutsideShortCycles, mem_occurrences]

private theorem short_cycle_degree_bound_of_exceptions {n p k : ℕ} {rows : Fin p → List (Fin n)}
    (x y : Fin n) (charged : Finset (Fin p))
    (chargeBound : charged.card ≤ (occurrences (fun r => (rows r).toFinset) y).card)
    (unique : ∀ {i j}, i ∈ occurrencesOutsideShortCycles rows x (4*k) → i ∉ charged →
      j ∈ occurrencesOutsideShortCycles rows x (4*k) → j ∉ charged → i = j) :
    (occurrencesOutsideShortCycles rows x (4*k)).card ≤
      (occurrences (fun r => (rows r).toFinset) y).card + 1 := by
  let outside := occurrencesOutsideShortCycles rows x (4*k)
  have exception : (outside \ charged).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j iOn jOn
    obtain ⟨iOutside,iUncharged⟩ := Finset.mem_sdiff.mp iOn
    obtain ⟨jOutside,jUncharged⟩ := Finset.mem_sdiff.mp jOn
    exact unique iOutside iUncharged jOutside jUncharged
  have cover : outside ⊆ charged ∪ (outside \ charged) := by
    intro i on
    by_cases pays : i ∈ charged
    · exact Finset.mem_union_left _ pays
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨on,pays⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add chargeBound exception))

/-- In an indexed fixed-profile degree-square minimizer, the number of
incidences at any label outside cycles of length at most `4*k` is at most
one above the original degree of any comparison label. -/
theorem minimum_vertexDegreeEnergy_occurrences_outside_short_cycles_le {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (minimal : ∀ other : Fin p → List (Fin n), (∀ j, (other j).Nodup) → localOrderAdmissible half k other →
      (∀ j, (other j).length = (rows j).length) → vertexDegreeEnergy rows ≤ vertexDegreeEnergy other)
    (x y : Fin n) :
    (occurrencesOutsideShortCycles rows x (4*k)).card ≤
      (occurrences (fun r => (rows r).toFinset) y).card + 1 := by
  let degreeRows (v : Fin n) := occurrences (fun r => (rows r).toFinset) v
  by_cases close : (degreeRows x).card ≤ (degreeRows y).card + 1
  · apply Nat.le_trans _ close
    apply Finset.card_le_card
    intro j on
    simpa [degreeRows, mem_occurrences] using (mem_occurrencesOutsideShortCycles.mp on).1
  apply short_cycle_degree_bound_of_exceptions x y (degreeRows y) le_rfl
  intro i j iOn iOff jOn jOff
  by_contra apart
  obtain ⟨first,noCycleI⟩ := mem_occurrencesOutsideShortCycles.mp iOn
  obtain ⟨second,noCycleJ⟩ := mem_occurrencesOutsideShortCycles.mp jOn
  have missingI : y ∉ rows i := by simpa [degreeRows, mem_occurrences] using iOff
  have missingJ : y ∉ rows j := by simpa [degreeRows, mem_occurrences] using jOff
  exact (minimum_vertexDegreeEnergy_one_of_two_incident_edges_on_short_cycle simple free minimal
    apart x y first second missingI missingJ (Nat.lt_of_not_ge close)).elim noCycleI noCycleJ

/-- The same bound holds for a distinct nonempty fixed-profile minimizer
at cutoff at least two. A singleton bearing the higher-degree label is
charged to the singleton bearing the comparison label. -/
theorem literal_minimum_vertexDegreeEnergy_occurrences_outside_short_cycles_le {n p k : ℕ} {half : Bool}
    {rows : Fin p → List (Fin n)} (simple : ∀ j, (rows j).Nodup) (free : localOrderAdmissible half k rows)
    (distinctRows : Function.Injective rows) (nonempty : ∀ j, rows j ≠ []) (two : 2 ≤ k)
    (minimal : ∀ other : Fin p → List (Fin n), Function.Injective other → (∀ j, other j ≠ [] ∧ (other j).Nodup) →
      localOrderAdmissible half k other → (∀ j, (other j).length = (rows j).length) →
      vertexDegreeEnergy rows ≤ vertexDegreeEnergy other)
    (x y : Fin n) :
    (occurrencesOutsideShortCycles rows x (4*k)).card ≤
      (occurrences (fun r => (rows r).toFinset) y).card + 1 := by
  classical
  let degreeRows (v : Fin n) := occurrences (fun r => (rows r).toFinset) v
  by_cases close : (degreeRows x).card ≤ (degreeRows y).card + 1
  · apply Nat.le_trans _ close
    apply Finset.card_le_card
    intro j on
    simpa [degreeRows, mem_occurrences] using (mem_occurrencesOutsideShortCycles.mp on).1
  have gap := Nat.lt_of_not_ge close
  have different : x ≠ y := by intro eq; subst y; omega
  let charged := (degreeRows x).filter fun r => y ∈ rows r ∨ rows r = [x]
  have chargeBound : charged.card ≤ (degreeRows y).card := by
    let target (r : Fin p) := if singleton : ∃ j, rows j = [y] then
      if rows r = [x] then Classical.choose singleton else r else r
    apply Finset.card_le_card_of_injOn target
    · intro r rOn
      have on := (Finset.mem_filter.mp rOn).2
      rw [show (target r : Fin p) ∈ (degreeRows y : Set (Fin p)) ↔ y ∈ rows (target r) by
        simp [degreeRows, mem_occurrences]]
      by_cases singleton : rows r = [x]
      · have low := literal_singleton_of_lower_degree simple free distinctRows nonempty minimal singleton gap
        simp only [target, dite_eq_left low, ite_eq_left singleton, Classical.choose_spec low, List.mem_singleton]
      · simpa [target,singleton] using on.resolve_right singleton
    · intro r rOn s sOn equal
      have originalNotSingleton (i) (on : i ∈ charged) : rows i ≠ [y] := by
        have xOn : x ∈ rows i := by simpa [degreeRows, mem_occurrences] using (Finset.mem_filter.mp on).1
        intro same
        exact different (by simpa [same] using xOn)
      by_cases rSingle : rows r = [x]
      · have low := literal_singleton_of_lower_degree simple free distinctRows nonempty minimal rSingle gap
        by_cases sSingle : rows s = [x]
        · exact distinctRows (rSingle.trans sSingle.symm)
        · have sIsLow : Classical.choose low = s := by simpa [target,low,rSingle,sSingle] using equal
          exact (originalNotSingleton s sOn (sIsLow ▸ Classical.choose_spec low)).elim
      by_cases sSingle : rows s = [x]
      · have low := literal_singleton_of_lower_degree simple free distinctRows nonempty minimal sSingle gap
        have rIsLow : r = Classical.choose low := by simpa [target,low,rSingle,sSingle] using equal
        exact (originalNotSingleton r rOn (rIsLow.symm ▸ Classical.choose_spec low)).elim
      · simpa [target,rSingle,sSingle] using equal
  apply short_cycle_degree_bound_of_exceptions x y charged chargeBound
  intro i j iOn iOff jOn jOff
  by_contra apart
  obtain ⟨first,noCycleI⟩ := mem_occurrencesOutsideShortCycles.mp iOn
  obtain ⟨second,noCycleJ⟩ := mem_occurrencesOutsideShortCycles.mp jOn
  have uncharged (r : Fin p) (xOn : x ∈ rows r) (off : r ∉ charged) :
      y ∉ rows r ∧ 2 ≤ (rows r).length := by
    have notCover : ¬ (y ∈ rows r ∨ rows r = [x]) := fun on =>
      off (Finset.mem_filter.mpr ⟨by simpa [degreeRows, mem_occurrences] using xOn,on⟩)
    refine ⟨fun on => notCover (Or.inl on),?_⟩
    cases row : rows r with
    | nil => exact (nonempty r row).elim
    | cons head tail =>
      cases tail with
      | nil =>
        have same : head = x := by simpa [row,eq_comm] using xOn
        exact (notCover (Or.inr (same ▸ row))).elim
      | cons => simp
  obtain ⟨missingI,longI⟩ := uncharged i first iOff
  obtain ⟨missingJ,longJ⟩ := uncharged j second jOff
  exact (literal_minimum_vertexDegreeEnergy_one_of_two_incident_edges_on_short_cycle simple free
    distinctRows nonempty two minimal apart longI longJ x y first second missingI missingJ gap).elim noCycleI noCycleJ

end OnlineReachabilityPreservers
