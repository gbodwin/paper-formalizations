import OnlineReachabilityPreservers.BalancedIncidenceLayerPaths
import OnlineReachabilityPreservers.IncidenceComponentLayers
import OnlineReachabilityPreservers.StarLayerForest

/-! Equitable loads on the occupied incidence components of each layer. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

private theorem component_occurrences_eq_of_active {I V A : Type*} [Fintype I]
    [LinearOrder I] [LinearOrder V] [DecidableEq A] (rows : I → List V)
    (owner : I → A) (pieces : A → I → List V)
    (whole : ∀ a i, pieces a i = if owner i = a then rows i else [])
    (unique : ∀ i v, v ∈ rows i → ∃! a, v ∈ activeListVertices (pieces a))
    (a : A) (v : V) (active : v ∈ activeListVertices (pieces a)) :
    occurrences (fun i => (pieces a i).toFinset) v = occurrences (fun i => (rows i).toFinset) v := by
  ext i
  simp only [mem_occurrences, List.mem_toFinset, whole]
  constructor
  · by_cases h : owner i = a <;> simp [h]
  · intro on
    have stays : pieces (owner i) i = rows i := by simp [whole]
    have own : v ∈ activeListVertices (pieces (owner i)) :=
      mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr (stays.symm ▸ on)⟩
    obtain ⟨_, _, each⟩ := unique i v on
    rw [ite_eq_left ((each _ own).trans (each _ active).symm)]
    exact on

/-- Split each equitable color class into its incidence components.
Each occupied component-label copy retains the degree of its entire
color class at that label, while each retained row is its whole color
sublist. The refined family keeps the exact total mass and occupied
copy counts. -/
theorem exists_equitable_component_layers_with_exact_profiles
    {n p count k : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (positive : 0 < count) :
    ∃ sizes : Fin count → ℕ, ∃ pieces : (Σₗ c, Fin (sizes c)) → Fin p → List (Fin n),
      (∀ a i, (pieces a i).Sublist (paths i)) ∧
      (∀ a, localOrderAdmissible half k (pieces a)) ∧
      (∀ a i, (pieces a i).length ≤ ((paths i).length + count - 1) / count) ∧
      (∀ a v, let m := (occurrences (fun i => (paths i).toFinset) v).card
        let d := (occurrences (fun i => (pieces a i).toFinset) v).card
        d = 0 ∨ m / count ≤ d ∧ d ≤ (m + count - 1) / count) ∧
      (∑ a, (activeListIndices (pieces a)).card) = ∑ i, min count (paths i).length ∧
      (∑ v, (occupiedLabelLayers pieces v).card) =
        ∑ v, min count (occurrences (fun i => (paths i).toFinset) v).card ∧
      (∑ a, ∑ i, (pieces a i).length) = ∑ i, (paths i).length := by
  classical
  obtain ⟨layers, sub, lengths, degrees, rowProfile, labelProfile, _⟩ :=
    exists_equitable_incidence_layer_sublists paths simple positive
  have admitted (c : Fin count) : localOrderAdmissible half k (layers c) :=
    localOrderAdmissible_of_sublist (half := half) simple (sub c) allowed
  obtain ⟨sizes, owner, refined, whole, admissible, _, unique, rows, labels, mass⟩ :=
    exists_incidence_component_refinement layers admitted
  let pieces (a : Σₗ c, Fin (sizes c)) := refined (ofLex a)
  refine ⟨sizes, pieces, ?_, fun a => admissible (ofLex a), ?_, ?_, ?_, ?_, ?_⟩
  · intro a i
    change (refined (ofLex a) i).Sublist (paths i)
    rcases ofLex a with ⟨c, d⟩
    rw [whole]
    by_cases h : owner c i = d
    · simpa [h] using sub c i
    · simp [h]
  · intro a i
    change (refined (ofLex a) i).length ≤ _
    rcases ofLex a with ⟨c, d⟩
    rw [whole]
    by_cases h : owner c i = d
    · simpa [h] using (lengths c i).2
    · simp [h]
  · intro a v
    dsimp only
    rcases order : ofLex a with ⟨c, d⟩
    by_cases active : v ∈ activeListVertices (refined ⟨c, d⟩)
    · apply Or.inr
      have degreeEq := component_occurrences_eq_of_active (layers c) (owner c)
        (fun a => refined ⟨c, a⟩) (whole c) (unique c) d v active
      simpa only [pieces, order, degreeEq] using degrees c v
    · apply Or.inl
      have empty : occurrences (fun i => (refined ⟨c, d⟩ i).toFinset) v = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro i on
        have member := (mem_occurrences (marks := fun j => (refined ⟨c, d⟩ j).toFinset)).mp on
        exact active (mem_biUnion.mpr ⟨i, mem_univ _, member⟩)
      simp [pieces, order, empty]
  · rw [← (Equiv.sum_comp (toLex : (Σ c, Fin (sizes c)) ≃ (Σₗ c, Fin (sizes c))) _)]
    change (∑ a, (activeListIndices (refined a)).card) = _
    rw [rows]
    simp only [activeListIndices, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simpa only [card_eq_sum_ones, sum_filter] using (rowProfile i).2
  · rw [sum_occupiedLabelLayers_card_eq,
      ← (Equiv.sum_comp (toLex : (Σ c, Fin (sizes c)) ≃ (Σₗ c, Fin (sizes c))) _)]
    change (∑ a, (activeListVertices (refined a)).card) = _
    rw [labels, ← sum_occupiedLabelLayers_card_eq]
    exact sum_congr rfl (fun v _ => (labelProfile v).2)
  · rw [← (Equiv.sum_comp (toLex : (Σ c, Fin (sizes c)) ≃ (Σₗ c, Fin (sizes c))) _)]
    change (∑ a, ∑ i, (refined a i).length) = _
    rw [mass, sum_comm]
    exact sum_congr rfl (fun i _ => (rowProfile i).1)

end OnlineReachabilityPreservers
