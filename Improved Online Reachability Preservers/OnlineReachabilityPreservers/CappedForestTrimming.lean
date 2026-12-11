import OnlineReachabilityPreservers.SingletonLayerMerging

/-! Keep a prescribed number of selected copies from a forest. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

private theorem layer_choice_subforest {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]
    {chosen clipped : V → Finset C} (subset : ∀ v, clipped v ⊆ chosen v)
    (forest : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic) :
    (pathIncidenceGraph (chosenLayerSupports clipped)).IsAcyclic := by
  have on {c : C} {v : V} (member : v ∈ chosenLayerSupports clipped c) :
      v ∈ chosenLayerSupports chosen c := by
    have selected : c ∈ clipped v := by simpa [chosenLayerSupports] using member
    simpa [chosenLayerSupports] using subset v selected
  let projection := pathIncidenceGraph_hom (I := C) (V := V) id id (fun {_ _} => on)
  have injective : Function.Injective projection :=
    Sum.map_injective.mpr ⟨Function.injective_id, Function.injective_id⟩
  exact forest.comap projection injective

/-- A forest of layer copies can be clipped to any per-label count
cap. If a cap multiplied by a bound on each old load meets the budget,
then the clipped choice meets the merged load budget. -/
theorem exists_forest_choices_clipped_by_count {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]
    (chosen : V → Finset C) (countCap loadBound mergedBound : V → ℕ) (load : V → C → ℕ)
    (forest : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic)
    (bounded : ∀ v c, c ∈ chosen v → load v c ≤ loadBound v)
    (room : ∀ v, countCap v * loadBound v ≤ mergedBound v) :
    ∃ clipped : V → Finset C, (∀ v, clipped v ⊆ chosen v) ∧
      (∀ v, (clipped v).card = min (chosen v).card (countCap v)) ∧
      (pathIncidenceGraph (chosenLayerSupports clipped)).IsAcyclic ∧
      ∀ v, (∑ c ∈ clipped v, load v c) ≤ mergedBound v := by
  classical
  choose clipped subset exactCount using fun v =>
    (chosen v).exists_subset_card_eq (min_le_left (chosen v).card (countCap v))
  refine ⟨clipped, subset, exactCount, layer_choice_subforest subset forest, ?_⟩
  intro v
  calc
    _ ≤ ∑ c ∈ clipped v, loadBound v := sum_le_sum (fun c onC => bounded v c (subset v onC))
    _ = (clipped v).card * loadBound v := by simp
    _ ≤ countCap v * loadBound v := by
      rw [exactCount]
      exact Nat.mul_le_mul_right _ (min_le_right _ _)
    _ ≤ _ := room v

private theorem sum_two_loads {C : Type*} [DecidableEq C] (t light : Finset C) (base : ℕ)
    (load : C → ℕ)
    (profile : ∀ c ∈ t, load c = base + if c ∈ light then 0 else 1) :
    (∑ c ∈ t, load c) = t.card * base + (t \ light).card := by
  calc
    _ = ∑ c ∈ t, (base + if c ∈ light then 0 else 1) := sum_congr rfl profile
    _ = (∑ _c ∈ t, base) + ∑ c ∈ t, (if c ∉ light then 1 else 0) := by
      rw [sum_add_distrib]
      congr 1
      exact sum_congr rfl (fun c _ => by by_cases h : c ∈ light <;> simp [h])
    _ = _ := by
      rw [← sum_filter]
      simp [sdiff_eq_filter]

/-- For loads equal to a common base or one more, the cheapest subset
of a prescribed size takes as many base-load copies as possible. -/
theorem exists_minimum_two_load_selection {C : Type*} [DecidableEq C]
    (s light : Finset C) (lightSub : light ⊆ s) (base size : ℕ) (fits : size ≤ s.card)
    (load : C → ℕ) (profile : ∀ c ∈ s, load c = base + if c ∈ light then 0 else 1) :
    ∃ t ⊆ s, t.card = size ∧ (∑ c ∈ t, load c) = size * base + (size - light.card) ∧
      ∀ other ⊆ s, other.card = size → (∑ c ∈ t, load c) ≤ ∑ c ∈ other, load c := by
  have lower (other : Finset C) (inside : other ⊆ s) (count : other.card = size) :
      size * base + (size - light.card) ≤ ∑ c ∈ other, load c := by
    rw [sum_two_loads other light base load (fun c on => profile c (inside on)), count]
    have exactCount := card_sdiff_add_card_inter other light
    have bound := card_le_card (show other ∩ light ⊆ light from inter_subset_right)
    omega
  obtain ⟨t, tSub, count, exactCost⟩ :
      ∃ t ⊆ s, t.card = size ∧ (∑ c ∈ t, load c) = size * base + (size - light.card) := by
    by_cases enough : size ≤ light.card
    · obtain ⟨t, contained, count⟩ := light.exists_subset_card_eq enough
      refine ⟨t, contained.trans lightSub, count, ?_⟩
      rw [sum_two_loads t light base load (fun c on => profile c (lightSub (contained on))),
        count, sdiff_eq_empty_iff_subset.mpr contained]
      simp [Nat.sub_eq_zero_of_le enough]
    · obtain ⟨t, contains, contained, count⟩ :=
        Finset.exists_subsuperset_card_eq lightSub (Nat.le_of_not_ge enough) fits
      refine ⟨t, contained, count, ?_⟩
      rw [sum_two_loads t light base load (fun c on => profile c (contained on)), count]
      have exactCount := card_sdiff_add_card_eq_card contains
      omega
  exact ⟨t, tSub, count, exactCost, fun other inside count' => exactCost ▸ lower other inside count'⟩

/-- Trim any chosen forest to prescribed counts at two adjacent load
levels, choosing the cheapest remaining copies at each label. The
retained choices still form a forest. -/
theorem exists_forest_choices_minimum_two_load {V C : Type*} [Fintype V]
    [LinearOrder V] [DecidableEq C] (chosen light : V → Finset C)
    (lightSub : ∀ v, light v ⊆ chosen v) (base count : V → ℕ) (load : V → C → ℕ)
    (forest : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic)
    (fits : ∀ v, count v ≤ (chosen v).card)
    (profile : ∀ v c, c ∈ chosen v → load v c = base v + if c ∈ light v then 0 else 1) :
    ∃ clipped : V → Finset C, (∀ v, clipped v ⊆ chosen v) ∧
      (∀ v, (clipped v).card = count v) ∧
      (pathIncidenceGraph (chosenLayerSupports clipped)).IsAcyclic ∧
      ∀ v, (∑ c ∈ clipped v, load v c) = count v * base v + (count v - (light v).card) := by
  classical
  choose clipped subset exactCount exactCost _ using fun v =>
    exists_minimum_two_load_selection (chosen v) (light v) (lightSub v) (base v) (count v)
      (fits v) (load v) (profile v)
  exact ⟨clipped, subset, exactCount, layer_choice_subforest subset forest, exactCost⟩


/-- The largest count that can be selected at two adjacent load levels
using at most the specified total load. -/
def cappedTwoLoadCount (available light base cap : ℕ) : ℕ :=
  Nat.findGreatest (fun t => t * base + (t - light) ≤ cap) available

/-- Subsets of a fixed chosen forest can attain the largest feasible
count at every label simultaneously. This optimizes within that
forest and preserves its acyclicity. -/
theorem exists_forest_choices_maximum_two_load {V C : Type*} [Fintype V]
    [LinearOrder V] [DecidableEq C] (chosen light : V → Finset C)
    (lightSub : ∀ v, light v ⊆ chosen v) (base cap : V → ℕ) (load : V → C → ℕ)
    (forest : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic)
    (profile : ∀ v c, c ∈ chosen v → load v c = base v + if c ∈ light v then 0 else 1) :
    ∃ clipped : V → Finset C, (∀ v, clipped v ⊆ chosen v) ∧
      (∀ v, (clipped v).card = cappedTwoLoadCount (chosen v).card (light v).card (base v) (cap v)) ∧
      (pathIncidenceGraph (chosenLayerSupports clipped)).IsAcyclic ∧
      (∀ v, (∑ c ∈ clipped v, load v c) ≤ cap v) ∧
      ∀ v other, other ⊆ chosen v → (∑ c ∈ other, load v c) ≤ cap v → other.card ≤ (clipped v).card := by
  let count (v : V) := cappedTwoLoadCount (chosen v).card (light v).card (base v) (cap v)
  have fits (v : V) : count v ≤ (chosen v).card := Nat.findGreatest_le _
  obtain ⟨clipped, subset, exactCount, subForest, cost⟩ :=
    exists_forest_choices_minimum_two_load chosen light lightSub base count load forest fits profile
  refine ⟨clipped, subset, exactCount, subForest, ?_, ?_⟩
  · intro v
    rw [cost]
    exact Nat.findGreatest_spec (P := fun t => t * base v + (t - (light v).card) ≤ cap v)
      (m := 0) (Nat.zero_le _) (by simp)
  · intro v other inside affordable
    rw [exactCount]
    apply Nat.le_findGreatest (card_le_card inside)
    obtain ⟨best, _, _, bestCost, minimal⟩ :=
      exists_minimum_two_load_selection (chosen v) (light v) (lightSub v) (base v) other.card
        (card_le_card inside) (load v) (profile v)
    exact bestCost ▸ (minimal other inside rfl).trans affordable


/-- When the selected copies have two adjacent degree values, trim a
fixed chosen forest to the largest allowed subsets. The exact remaining
support count can then be used in the rectangle and peeling bound. -/
theorem frozen_of_degree_capped_two_load_forest_with_room
    {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (chosen light : V → Finset C) (base : V → ℕ)
    (simple : ∀ c i, (paths c i).Nodup)
    {half : Bool} {k n p M retention : ℕ} (allowed : ∀ c, localOrderAdmissible half k (paths c))
    (chosenOccupied : ∀ v, chosen v ⊆ occupiedLabelLayers paths v)
    (lightSub : ∀ v, light v ⊆ chosen v)
    (profile : ∀ v c, c ∈ chosen v →
      (occurrences (fun i => (paths c i).toFinset) v).card = base v + if c ∈ light v then 0 else 1)
    (forest : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (vertexFit : 3 * (∑ v, ((occupiedLabelLayers paths v).card -
      (cappedTwoLoadCount (chosen v).card (light v).card (base v) (4 * M / n) - 1))) ≤ 4 * n)
    (rowFit : 3 * (∑ c, (activeListIndices (paths c)).card) ≤ 4 * p)
    (lengthCap : ∀ c i, (paths c i).length ≤ 4 * M / p)
    (degreeCap : ∀ v c, (occurrences (fun i => (paths c i).toFinset) v).card ≤ 4 * M / n)
    (massCap : (∑ c, ∑ i, (paths c i).length) ≤ M)
    (massFloor : 8 * (retention + 2) * M ≤ 9 * retention * (∑ c, ∑ i, (paths c i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨clipped, subset, exactCount, trimmed, fits, _⟩ :=
    exists_forest_choices_maximum_two_load chosen light lightSub base (fun _ => 4 * M / n)
      (fun v c => (occurrences (fun i => (paths c i).toFinset) v).card) forest profile
  have occupied (v : V) : clipped v ⊆ occupiedLabelLayers paths v :=
    (subset v).trans (chosenOccupied v)
  refine frozen_of_forest_merged_layers_with_room paths clipped simple allowed trimmed hn hp dense long
    ?_ rowFit lengthCap degreeCap fits massCap massFloor
  change 3 * (∑ v, ((occupiedLabelLayers paths v).card -
    (((occupiedLabelLayers paths v) ∩ clipped v).card - 1))) ≤ 4 * n
  simp_rw [fun v => inter_eq_right.mpr (occupied v), exactCount]
  exact vertexFit

end OnlineReachabilityPreservers
