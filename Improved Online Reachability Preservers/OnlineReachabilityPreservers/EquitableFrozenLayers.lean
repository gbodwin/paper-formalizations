import OnlineReachabilityPreservers.BalancedIncidenceLayerPaths

/-! Fitting equitable layers using their exact occupied counts. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

/-- Removing unused labels and empty rows preserves the exact degree of
each retained vertex. -/
theorem activeListPaths_degree_exact {J W : Type*} [Fintype J] [LinearOrder J] [LinearOrder W]
    (paths : J → List W) (v : activeListVertices paths) :
    (occurrences (fun i => (activeListPaths paths i).toFinset) v).card =
      (occurrences (fun i => (paths i).toFinset) v.val).card := by
  classical
  have original {i : activeListIndices paths} :
      i ∈ occurrences (fun j => (activeListPaths paths j).toFinset) v ↔
        v.val ∈ paths i.val := by
    rw [mem_occurrences, List.mem_toFinset]
    exact mem_restrictListPath
  apply Finset.card_bij (fun i _ => i.val)
  · intro i on
    exact mem_occurrences.mpr (List.mem_toFinset.mpr (original.mp on))
  · intro i _ j _ equal
    exact Subtype.ext equal
  · intro i on
    have used : v.val ∈ paths i := List.mem_toFinset.mp
      ((mem_occurrences (marks := fun j => (paths j).toFinset) (i := i)).mp on)
    have active : i ∈ activeListIndices paths :=
      mem_filter.mpr ⟨mem_univ _, fun empty => by simp [empty] at used⟩
    exact ⟨⟨i, active⟩, original.mpr used, rfl⟩

private theorem positive_equitable_load_caps {count budget mass m load : ℕ}
    (posCount : 0 < count) (posBudget : 0 < budget) (posLoad : 0 < load)
    (floor : m / count ≤ load) (ceil : load ≤ (m + count - 1) / count)
    (realizes : 0 < m → mass ≤ 4 * max 1 (m / count) * budget ∧
        ((m + count - 1) / count) * budget ≤ 4 * mass) :
    (mass : ℝ) / (4 * (budget : ℝ)) ≤ (load : ℝ) ∧
      (load : ℝ) ≤ 4 * (mass : ℝ) / (budget : ℝ) := by
  have nonzero : 0 < m := by
    by_contra! zero
    have small : m + count - 1 < count := by omega
    rw [Nat.div_eq_of_lt small] at ceil
    omega
  obtain ⟨low, high⟩ := realizes nonzero
  have lower : mass ≤ 4 * load * budget :=
    low.trans (Nat.mul_le_mul_right budget (Nat.mul_le_mul_left 4 (max_le posLoad floor)))
  have upper : load * budget ≤ 4 * mass := (Nat.mul_le_mul_right budget ceil).trans high
  have realPos : (0 : ℝ) < budget := by exact_mod_cast posBudget
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [show (load : ℝ) * (4 * budget) = 4 * load * budget by ring]
    exact_mod_cast lower
  · apply (le_div_iff₀ realPos).mpr
    exact_mod_cast upper

/-- Equitable layers give a mass-preserving cleaning, with the original
caps and budgets, whenever the exact occupied counts and the rounded
positive local profiles fit those budgets and caps. At cutoffs of at
least two and starting mean length strictly above four, the output rows
are also distinct. -/
theorem frozen_equitable_path_layers_where_occupied_fit
    {n p count k N P M : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (positive : 0 < count) (posN : 0 < N) (posP : 0 < P)
    (vertexFit : (∑ v, min count (occurrences (fun i => (paths i).toFinset) v).card) ≤ N)
    (rowFit : (∑ i, min count (paths i).length) ≤ P)
    (degreeBounds : ∀ v,
      let m := (occurrences (fun i => (paths i).toFinset) v).card
      0 < m → M ≤ 4 * max 1 (m / count) * N ∧ ((m + count - 1)/count) * N ≤ 4 * M)
    (lengthBounds : ∀ i,
      let m := (paths i).length
      0 < m → M ≤ 4 * max 1 (m / count) * P ∧ ((m + count - 1)/count) * P ≤ 4 * M) :
    ∃ n' ≤ N, ∃ p' ≤ P, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      frozenListCaps N P M clean ∧ (∑ i, (clean i).length) = (∑ i, (paths i).length) ∧
      (2 ≤ k → 4 * P < M → Function.Injective clean) := by
  obtain ⟨family, valid, legal, mass, numRows, numVertices, rowLocal, vertexLocal⟩ :=
    exists_equitable_path_layers_with_occupied_counts paths simple allowed positive
  let compact := activeListPaths family
  have compactSimple := activeListPaths_simple family valid
  have compactLegal := activeListPaths_admissible family valid legal
  have compactLength (i : activeListIndices family) :
      (compact i).length = (family i.val).length := activeListPaths_length family valid i
  have compactNonempty (i : activeListIndices family) : compact i ≠ [] := by
    apply List.length_pos_iff.mp
    rw [compactLength]
    exact List.length_pos_iff.mpr (mem_filter.mp i.property).2
  have compactCaps : frozenListCaps N P M compact := by
    constructor
    · intro v
      have posLoad : 0 < (occurrences (fun i => (family i).toFinset) v.val).card := by
        obtain ⟨i, _, on⟩ := mem_biUnion.mp v.property
        exact Finset.card_pos.mpr ⟨i, mem_occurrences.mpr on⟩
      rw [activeListPaths_degree_exact family v]
      exact positive_equitable_load_caps positive posN posLoad (vertexLocal v).1
        (vertexLocal v).2 (degreeBounds (ofLex v.val).1)
    · intro i
      have posLoad : 0 < (family i.val).length :=
        List.length_pos_iff.mpr (mem_filter.mp i.property).2
      rw [compactLength]
      exact positive_equitable_load_caps positive posP posLoad (rowLocal i).1
        (rowLocal i).2 (lengthBounds (ofLex i.val).1)
  let clean := relabelListPathsFin compact
  obtain ⟨ss, aa, mm, dd, ll⟩ := relabelListPathsFin_spec compact compactSimple compactLegal
  have targetV : Fintype.card (activeListVertices family) ≤ N := by
    rw [Fintype.card_coe, numVertices]
    exact vertexFit
  have targetP : Fintype.card (activeListIndices family) ≤ P := by
    rw [Fintype.card_coe, numRows]
    exact rowFit
  have targetCaps : frozenListCaps N P M clean :=
    ⟨fun v => by rw [dd]; exact compactCaps.1 _,
      fun i => by rw [ll]; exact compactCaps.2 _⟩
  refine ⟨_, targetV, _, targetP, clean, ?_, aa, targetCaps, ?_, ?_⟩
  · intro i
    exact ⟨by apply List.length_pos_iff.mp; rw [ll]; exact List.length_pos_iff.mpr (compactNonempty _),
      ss i⟩
  · calc
      _ = ∑ i, (compact i).length := mm
      _ = _ := (activeListPaths_mass family valid).trans mass
  · intro two dense
    have lower : (1 : ℝ) < (M : ℝ) / (4 * (P : ℝ)) := by
      have positiveP : (0 : ℝ) < P := by exact_mod_cast posP
      apply (lt_div_iff₀ (by positivity)).mpr
      rw [one_mul]
      exact_mod_cast dense
    have long (i) : 1 < (clean i).length := by exact_mod_cast lower.trans_le (targetCaps.2 i).1
    have halfFree : HalfBridgeFree (SourceAudit.BeforeIn clean) k := by
      cases half
      · exact (show BridgeFree (SourceAudit.BeforeIn clean) k from aa).halfFree
      · exact aa
    exact nontrivial_halfFree_paths_injective ss long two halfFree

/-- Fit equitable layers using the rectangle estimate and peeling.
The rounded upper caps suffice even when each occupied support has
up to four thirds of its original budget. -/
theorem regularization_list_frozen_of_equitable_layers_with_room
    {n p count k N P M retention : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (positive : 0 < count)
    (hn : 0 < N) (hp : 0 < P) (dense : N ≤ M) (long : P ≤ M)
    (vertexFit : 3 * (∑ v, min count (occurrences (fun i => (paths i).toFinset) v).card) ≤ 4 * N)
    (rowFit : 3 * (∑ i, min count (paths i).length) ≤ 4 * P)
    (lengthCap : ∀ i, ((paths i).length + count - 1) / count ≤ 4 * M / P)
    (degreeCap : ∀ v, ((occurrences (fun i => (paths i).toFinset) v).card + count - 1) / count ≤ 4 * M / N)
    (massCap : (∑ i, (paths i).length) ≤ M)
    (massFloor : 8 * (retention + 2) * M ≤ 9 * retention * (∑ i, (paths i).length)) :
    ∃ n' ≤ N, ∃ p' ≤ P, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps N P M clean := by
  obtain ⟨family, valid, legal, mass, numRows, numVertices, rowLocal, vertexLocal⟩ :=
    exists_equitable_path_layers_with_occupied_counts paths simple allowed positive
  let compact := activeListPaths family
  have compactSimple := activeListPaths_simple family valid
  have compactLegal := activeListPaths_admissible family valid legal
  have compactMass : (∑ i, (compact i).length) = ∑ i, (paths i).length :=
    (activeListPaths_mass family valid).trans mass
  refine regularization_list_frozen_after_caps_with_room_of_mass compact compactSimple compactLegal
    hn hp dense long ?_ ?_ ?_ ?_ (compactMass.trans_le massCap) ?_
  · simpa only [Fintype.card_coe, numVertices]
  · simpa only [Fintype.card_coe, numRows]
  · intro i
    rw [activeListPaths_length family valid]
    exact (rowLocal i.val).2.trans (lengthCap _)
  · intro v
    exact (activeListPaths_degree_exact family v).trans_le
      ((vertexLocal v.val).2.trans (degreeCap _))
  · rw [compactMass]
    exact massFloor

end OnlineReachabilityPreservers
