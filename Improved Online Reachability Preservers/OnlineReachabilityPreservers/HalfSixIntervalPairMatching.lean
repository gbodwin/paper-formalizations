import OnlineReachabilityPreservers.FrozenIncidenceCutCleaning
import OnlineReachabilityPreservers.HalfSixJointPatternCount
import OnlineReachabilityPreservers.HalfSixPrePruningRepair

/-! Incidence covers from matchings of paired interval obstruction supports. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem exists_bipartite_cover_and_unit_capped_subrows {I V : Type*}
    [Fintype I] [LinearOrder I] [Fintype V] [LinearOrder V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) :
    ∃ (rows : Finset I) (vertices : Finset V) (kept : I → List V),
      (∀ i, (kept i).Sublist (paths i)) ∧ (∀ i, (kept i).length ≤ 1) ∧
      (∀ v, (occurrences (fun i => (kept i).toFinset) v).card ≤ 1) ∧
      (∀ i v, v ∈ paths i → i ∈ rows ∨ v ∈ vertices) ∧
      rows.card + vertices.card = ∑ i, (kept i).length := by
  classical
  obtain ⟨A, B, kept, sub, length, degree, _, mass, saturation⟩ :=
    exists_optimal_subrows_and_saturated_cut paths simple 1 1
  let active := B.filter (fun i => 0 < ((paths i).toFinset ∩ A).card)
  let rows := Bᶜ ∪ active
  let vertices := Aᶜ
  have limited := (saturation.side_bounds simple sub length degree).1
  have activeCount : active.card = ∑ i ∈ B, ((paths i).toFinset ∩ A).card := by
    rw [show active.card = ∑ i ∈ B, if 0 < ((paths i).toFinset ∩ A).card then 1 else 0
      from card_filter _ _]
    apply sum_congr rfl
    intro i inside
    have cap := limited i inside
    split <;> omega
  have apart : Disjoint Bᶜ active :=
    Finset.disjoint_left.mpr (fun i off on => (mem_compl.mp off) (mem_filter.mp on).1)
  refine ⟨rows, vertices, kept, sub, length, degree, ?_, ?_⟩
  · intro i v present
    by_cases left : i ∈ B
    · by_cases right : v ∈ A
      · have on : v ∈ (paths i).toFinset ∩ A := mem_inter.mpr ⟨List.mem_toFinset.mpr present, right⟩
        exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨left,card_pos.mpr ⟨v,on⟩⟩))
      · exact Or.inr (mem_compl.mpr right)
    · exact Or.inl (mem_union_left _ (mem_compl.mpr left))
  · rw [show rows.card = Bᶜ.card + active.card from card_union_of_disjoint apart, activeCount, mass]
    simp [vertices, incidenceSubrowCutCapacity, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]


/-- A matching uses distinct left vertices and distinct right vertices. -/
def BipartitePairMatching {U V : Type*} [DecidableEq U] [DecidableEq V]
    (edges chosen : Finset (U × V)) : Prop :=
  chosen ⊆ edges ∧ Set.InjOn Prod.fst (chosen : Set (U × V)) ∧ Set.InjOn Prod.snd (chosen : Set (U × V))

/-- A finite bipartite edge set has a vertex cover and a matching
of the same size. The chosen cover vertices belong to the input support. -/
theorem exists_bipartite_pair_cover_and_matching {U V : Type*}
    [DecidableEq U] [DecidableEq V] (edges : Finset (U × V)) :
    ∃ (A : Finset U) (B : Finset V) (chosen : Finset (U × V)),
      A ⊆ edges.image Prod.fst ∧ B ⊆ edges.image Prod.snd ∧
      (∀ e ∈ edges, e.1 ∈ A ∨ e.2 ∈ B) ∧
      BipartitePairMatching edges chosen ∧ A.card + B.card = chosen.card := by
  classical
  let left := edges.image Prod.fst
  let right := edges.image Prod.snd
  let _ : LinearOrder ↥left := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let _ : LinearOrder ↥right := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let _ : DecidableEq ↥right := (inferInstance : LinearOrder ↥right).toDecidableEq
  let neighbors (i : left) : List right :=
    (univ.filter (fun v : right => (i.val,v.val) ∈ edges)).toList
  have neighbor (i : left) (v : right) : v ∈ neighbors i ↔ (i.val,v.val) ∈ edges := by
    simp only [neighbors, mem_toList, mem_filter, mem_univ, true_and]
  have unique (i : left) : (neighbors i).Nodup := nodup_toList _
  obtain ⟨rows, cols, kept, sub, length, degree, cover, count⟩ :=
    exists_bipartite_cover_and_unit_capped_subrows neighbors unique
  let liftLeft : left ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
  let liftRight : right ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let lift : left × right ↪ U × V :=
    ⟨fun x => (x.1.val,x.2.val),
      fun _ _ equal => Prod.ext (Subtype.ext (congrArg Prod.fst equal)) (Subtype.ext (congrArg Prod.snd equal))⟩
  let selected : Finset (left × right) := univ.filter (fun x => x.2 ∈ kept x.1)
  let chosen := selected.map lift
  have selected_mem (x : left × right) : x ∈ selected ↔ x.2 ∈ kept x.1 := by
    simp only [selected, mem_filter, mem_univ, true_and]
  have keptSimple (i : left) : (kept i).Nodup := (sub i).nodup (unique i)
  have leftEqual {i : left} {x y : right} (a : x ∈ kept i) (b : y ∈ kept i) : x = y := by
    have small : (kept i).toFinset.card ≤ 1 := by rw [List.toFinset_card_of_nodup (keptSimple i)]; exact length i
    exact card_le_one.mp small x (List.mem_toFinset.mpr a) y (List.mem_toFinset.mpr b)
  have rightEqual {i j : left} {x : right} (a : x ∈ kept i) (b : x ∈ kept j) : i = j :=
    card_le_one.mp (degree x) i (mem_occurrences.mpr (List.mem_toFinset.mpr a))
      j (mem_occurrences.mpr (List.mem_toFinset.mpr b))
  have selectMass : selected.card = ∑ i, (kept i).length := by
    unfold selected
    rw [card_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [← card_filter, List.toFinset_card_of_nodup (keptSimple i) |>.symm]
    congr 1
    ext v
    simp
  refine ⟨rows.map liftLeft, cols.map liftRight, chosen, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a on
    obtain ⟨i, _, rfl⟩ := mem_map.mp on
    exact i.property
  · rintro b on
    obtain ⟨v, _, rfl⟩ := mem_map.mp on
    exact v.property
  · rintro ⟨a,b⟩ on
    let i : left := ⟨a,mem_image_of_mem Prod.fst on⟩
    let v : right := ⟨b,mem_image_of_mem Prod.snd on⟩
    rcases cover i v ((neighbor i v).mpr on) with row | col
    · exact Or.inl (mem_map.mpr ⟨i,row,rfl⟩)
    · exact Or.inr (mem_map.mpr ⟨v,col,rfl⟩)
  · constructor
    · rintro e on
      obtain ⟨x, chosenCell, rfl⟩ := mem_map.mp on
      exact (neighbor _ _).mp ((sub x.1).subset ((selected_mem x).mp chosenCell))
    constructor
    · rintro _ a _ b same
      obtain ⟨x, xOn, rfl⟩ := mem_map.mp a
      obtain ⟨y, yOn, rfl⟩ := mem_map.mp b
      have eq : x.1 = y.1 := Subtype.ext same
      have snd := leftEqual ((selected_mem x).mp xOn) (eq.symm ▸ (selected_mem y).mp yOn)
      exact congrArg lift (Prod.ext eq snd)
    · rintro _ a _ b same
      obtain ⟨x, xOn, rfl⟩ := mem_map.mp a
      obtain ⟨y, yOn, rfl⟩ := mem_map.mp b
      have eq : x.2 = y.2 := Subtype.ext same
      have fst := rightEqual ((selected_mem x).mp xOn) (eq.symm ▸ (selected_mem y).mp yOn)
      exact congrArg lift (Prod.ext fst eq)
  · rw [card_map, card_map, show chosen.card = selected.card from card_map lift, selectMass, count]


/-- Every cover of a bipartite edge set costs at least the size of
any matching in that edge set. -/
theorem BipartitePairMatching.card_le_cover {U V : Type*} [DecidableEq U] [DecidableEq V]
    {edges chosen : Finset (U × V)} (matching : BipartitePairMatching edges chosen)
    (A : Finset U) (B : Finset V) (cover : ∀ e ∈ edges, e.1 ∈ A ∨ e.2 ∈ B) :
    chosen.card ≤ A.card + B.card := by
  classical
  let select (e : U × V) : U ⊕ V := if e.1 ∈ A then .inl e.1 else .inr e.2
  have maps : Set.MapsTo select (chosen : Set (U × V)) (A.disjSum B : Set (U ⊕ V)) := by
    intro e on
    have hit := cover e (matching.1 on)
    by_cases left : e.1 ∈ A
    · exact mem_disjSum.mpr (Or.inl ⟨_,left,by simp [select,left]⟩)
    · exact mem_disjSum.mpr (Or.inr ⟨_,hit.resolve_left left,by simp [select,left]⟩)
  have injective : Set.InjOn select (chosen : Set (U × V)) := by
    intro a ha b hb same
    by_cases leftA : a.1 ∈ A <;> by_cases leftB : b.1 ∈ A
    · exact matching.2.1 ha hb (by simpa [select,leftA,leftB] using same)
    · simp [select,leftA,leftB] at same
    · simp [select,leftA,leftB] at same
    · exact matching.2.2 ha hb (by simpa [select,leftA,leftB] using same)
  simpa only [card_disjSum] using card_le_card_of_injOn select maps injective


/-- A disjoint packing of entire obstructions gives a matching of the
same size when their bridge and cycle supports are kept separate. -/
theorem exists_interval_pair_matching_of_disjoint_packing {n p : ℕ}
    (paths : Fin p → List (Fin n)) (packing : Finset (Finset (Fin p × Fin n)))
    (inside : packing ⊆ halfSixIntervalRepairPatterns paths)
    (disjoint : (packing : Set (Finset (Fin p × Fin n))).PairwiseDisjoint id) :
    ∃ chosen, BipartitePairMatching (halfSixIntervalRepairPairs paths) chosen ∧
      chosen.card = packing.card := by
  classical
  have lifted (pattern : packing) : ∃ pair ∈ halfSixIntervalRepairPairs paths,
      pair.1 ∪ pair.2 = pattern.val := by
    have on := inside pattern.property
    rw [halfSixIntervalRepairPatterns_eq_pair_unions] at on
    exact mem_image.mp on
  choose select pairIn recovers using lifted
  have endpoints (part : (Finset (Fin p × Fin n) × Finset (Fin p × Fin n)) → Finset (Fin p × Fin n))
      (nonempty : ∀ pattern : packing, (part (select pattern)).Nonempty)
      (within : ∀ pattern : packing, part (select pattern) ⊆ pattern.val) :
      Function.Injective (part ∘ select) := by
    intro a b same
    apply Subtype.ext
    by_contra unequal
    obtain ⟨cell, on⟩ := nonempty a
    change part (select a) = part (select b) at same
    have also : cell ∈ part (select b) := same ▸ on
    exact Finset.disjoint_left.mp (disjoint a.property b.property unequal) (within a on) (within b also)
  have fstInj : Function.Injective (Prod.fst ∘ select) :=
    endpoints Prod.fst (fun a => (halfSixIntervalRepairPairs_supported (pairIn a)).1)
      (fun a => (recovers a) ▸ subset_union_left)
  have sndInj : Function.Injective (Prod.snd ∘ select) :=
    endpoints Prod.snd (fun a => (halfSixIntervalRepairPairs_supported (pairIn a)).2.1)
      (fun a => (recovers a) ▸ subset_union_right)
  let chosen := (univ : Finset packing).image select
  refine ⟨chosen, ?_, ?_⟩
  · constructor
    · intro e on
      obtain ⟨a, _, rfl⟩ := mem_image.mp on
      exact pairIn a
    constructor
    · intro e eOn f fOn same
      obtain ⟨a, _, rfl⟩ := mem_image.mp eOn
      obtain ⟨b, _, rfl⟩ := mem_image.mp fOn
      exact congrArg select (fstInj same)
    · intro e eOn f fOn same
      obtain ⟨a, _, rfl⟩ := mem_image.mp eOn
      obtain ⟨b, _, rfl⟩ := mem_image.mp fOn
      exact congrArg select (sndInj same)
  · have selectInj : Function.Injective select := fun _ _ same => fstInj (congrArg Prod.fst same)
    rw [show chosen.card = (univ : Finset packing).card from card_image_of_injective _ selectInj,
      card_univ, Fintype.card_coe]

/-- A maximum matching of the interval support pairs bounds the
incidence cover. Equal supports and shared incidences can reduce the cost. -/
theorem exists_halfSixInterval_cover_of_pair_matching_bound {n p P : ℕ}
    (paths : Fin p → List (Fin n))
    (bounded : ∀ chosen, BipartitePairMatching (halfSixIntervalRepairPairs paths) chosen →
      chosen.card ≤ P) :
    ∃ deleted ⊆ pieceIncidences paths univ, HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      deleted.card ≤ P ∧ 11 * deleted.card ≤ 5 * P + (pieceIncidences paths univ).card := by
  classical
  let edges := halfSixIntervalRepairPairs paths
  obtain ⟨A, B, chosen, insideA, insideB, cover, matching, count⟩ :=
    exists_bipartite_pair_cover_and_matching edges
  let support := A ∪ B
  have supported (s : support) : s.val.card = 6 ∧ s.val ⊆ pieceIncidences paths univ := by
    rcases mem_union.mp s.property with left | right
    · obtain ⟨pair, on, same⟩ := mem_image.mp (insideA left)
      exact ⟨same ▸ (halfSixIntervalRepairPairs_card_eq_six on).1,
        same ▸ (halfSixIntervalRepairPairs_supported on).2.2.1⟩
    · obtain ⟨pair, on, same⟩ := mem_image.mp (insideB right)
      exact ⟨same ▸ (halfSixIntervalRepairPairs_card_eq_six on).2,
        same ▸ (halfSixIntervalRepairPairs_supported on).2.2.2⟩
  have supportSize : support.card ≤ P :=
    (card_union_le A B).trans (count.le.trans (bounded _ matching))
  have intervalOfHits (deleted : Finset (Fin p × Fin n))
      (hits : ∀ s ∈ support, (s ∩ deleted).Nonempty) :
      HalfSixIntervalTriangleIncidenceCover paths deleted := by
    apply (hits_halfSixIntervalRepairPatterns_iff paths _).mp
    intro cells on
    rw [halfSixIntervalRepairPatterns_eq_pair_unions] at on
    obtain ⟨pair, inside, rfl⟩ := mem_image.mp on
    exact (cover pair inside).elim
      (fun left => (hits _ (mem_union_left _ left)).mono (inter_subset_inter subset_union_left Subset.rfl))
      (fun right => (hits _ (mem_union_right _ right)).mono (inter_subset_inter subset_union_right Subset.rfl))
  have nonempty (s : support) : s.val.Nonempty := card_pos.mp (by rw [(supported s).1]; decide)
  let select (s : support) := (nonempty s).choose
  have present (s : support) : select s ∈ s.val := (nonempty s).choose_spec
  let one := (univ : Finset support).image select
  have oneWithin : one ⊆ pieceIncidences paths univ := by
    rintro cell on
    obtain ⟨s, _, rfl⟩ := mem_image.mp on
    exact (supported s).2 (present s)
  have oneHits (s : Finset (Fin p × Fin n)) (on : s ∈ support) : (s ∩ one).Nonempty := by
    let selected : support := ⟨s,on⟩
    exact ⟨select selected, mem_inter.mpr ⟨present selected, mem_image_of_mem select (mem_univ _)⟩⟩
  have simpleBound : one.card ≤ P :=
    (show one.card ≤ support.card by simpa only [card_univ, Fintype.card_coe] using
      (card_image_le (s := (univ : Finset support)) (f := select))).trans supportSize
  obtain ⟨greedy, greedyWithin, greedyHits, cost⟩ := finite_hitting_set_card 5
    (pieceIncidences paths univ) support (fun s on => (supported ⟨s,on⟩).2)
    (fun s on => (supported ⟨s,on⟩).1.ge)
  have bound : 11 * greedy.card ≤ 5 * P + (pieceIncidences paths univ).card :=
    cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ supportSize) _)
  by_cases smaller : one.card ≤ greedy.card
  · exact ⟨one, oneWithin, intervalOfHits one oneHits, simpleBound,
      (Nat.mul_le_mul_left _ smaller).trans bound⟩
  · exact ⟨greedy, greedyWithin, intervalOfHits greedy greedyHits,
      (le_of_not_ge smaller).trans simpleBound, bound⟩

/-- A small matching in the graph of interval support pairs gives the
indexed half-six cleaning guarantee at the output averages. -/
theorem regularization_list_output_average_half_six_of_interval_pair_matching
    {n p : ℕ} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (bounded : ∀ chosen, BipartitePairMatching (halfSixIntervalRepairPairs paths) chosen →
      10 * chosen.card ≤ 9 * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1568 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  let P := 9 * M / 10
  obtain ⟨deleted, supported, cover, _, loss⟩ := exists_halfSixInterval_cover_of_pair_matching_bound
    (P := P) paths (fun chosen matching => by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
      simpa only [Nat.mul_comm] using bounded chosen matching)
  have scale : 10 * P ≤ 9 * M := Nat.mul_div_le _ _
  rw [pieceIncidences_card simple univ] at loss
  change 11 * deleted.card ≤ 5 * P + M at loss
  refine regularization_list_output_average_half_six_of_pre_pruning_interval_cover (r := 4)
    paths simple free deleted cover ?_ hn hp dense long
  dsimp only
  rw [inter_eq_right.mpr supported]
  omega

/-- The matching bound also gives distinct nonempty output for valid
distinct nonempty input, preserving the same cutoff. -/
theorem regularization_literal_output_average_half_six_of_interval_pair_matching
    {n p : ℕ} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (bounded : ∀ chosen, BipartitePairMatching (halfSixIntervalRepairPairs paths) chosen →
      10 * chosen.card ≤ 9 * (∑ i, (paths i).length))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ 28224 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  let P := 9 * M / 10
  obtain ⟨deleted, supported, cover, _, loss⟩ := exists_halfSixInterval_cover_of_pair_matching_bound
    (P := P) paths (fun chosen matching => by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
      simpa only [Nat.mul_comm] using bounded chosen matching)
  have scale : 10 * P ≤ 9 * M := Nat.mul_div_le _ _
  rw [pieceIncidences_card (fun i => (valid i).2) univ] at loss
  change 11 * deleted.card ≤ 5 * P + M at loss
  refine regularization_literal_output_average_half_six_of_pre_pruning_interval_cover (r := 4)
    paths distinct valid free deleted cover ?_ hn hp dense
  dsimp only
  rw [inter_eq_right.mpr supported]
  omega

end OnlineReachabilityPreservers
