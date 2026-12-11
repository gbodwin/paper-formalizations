import OnlineReachabilityPreservers.IncidenceGirthCleaning

/-! Refine a layer into its incidence components with no occupied copies added. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

local notation "Before" => SourceAudit.BeforeIn

/-- Every path can be assigned to the connected component of its incidence
graph. Nonempty rows stay whole and each occupied vertex belongs to exactly
one component layer. Empty rows do not contribute mass or occupied support. -/
theorem exists_incidence_component_layers {I V : Type*} [Fintype I] [Fintype V]
    [LinearOrder I] [LinearOrder V] (paths : I → List V)
    {half : Bool} {k : ℕ} (admitted : localOrderAdmissible half k paths) :
    ∃ count : ℕ, ∃ owner : I → Fin count, ∃ layers : Fin count → I → List V,
      (∀ c i, layers c i = if owner i = c then paths i else []) ∧
      (∀ c, localOrderAdmissible half k (layers c)) ∧
      (∀ i j, owner i = owner j ↔ (pathIncidenceGraph paths).Reachable (.inl i) (.inl j)) ∧
      (∀ i v, v ∈ paths i → ∃! c, v ∈ activeListVertices (layers c)) ∧
      (∑ c, (activeListIndices (layers c)).card) = (activeListIndices paths).card ∧
      (∑ c, (activeListVertices (layers c)).card) = (activeListVertices paths).card ∧
      (∑ c, ∑ i, (layers c i).length) = ∑ i, (paths i).length := by
  classical
  let G := pathIncidenceGraph paths
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let encode := Fintype.equivFin G.ConnectedComponent
  let owner (i : I) := encode (G.connectedComponentMk (.inl i))
  let label (v : V) := encode (G.connectedComponentMk (.inr v))
  let layers (c) (i : I) := if owner i = c then paths i else []
  have common (i : I) (v : V) (on : v ∈ paths i) : owner i = label v :=
    congrArg encode (ConnectedComponent.connectedComponentMk_eq_of_adj
      (show G.Adj (.inl i) (.inr v) from on))
  have activeRows (c : Fin (Fintype.card G.ConnectedComponent)) :
      activeListIndices (layers c) = (activeListIndices paths).filter (fun i => owner i = c) := by
    ext i
    by_cases h : owner i = c <;> simp [activeListIndices, layers, h]
  have activeLabels (c : Fin (Fintype.card G.ConnectedComponent)) :
      activeListVertices (layers c) = (activeListVertices paths).filter (fun v => label v = c) := by
    ext v
    simp only [activeListVertices, mem_biUnion, mem_univ, true_and, List.mem_toFinset, mem_filter]
    constructor
    · rintro ⟨i, on⟩
      by_cases h : owner i = c
      · have mem : v ∈ paths i := by simpa [layers, h] using on
        exact ⟨⟨i, mem⟩, (common i v mem).symm.trans h⟩
      · simp [layers, h] at on
    · rintro ⟨⟨i, on⟩, tag⟩
      exact ⟨i, by simpa [layers, (common i v on).trans tag] using on⟩
  refine ⟨_, owner, layers, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    have lifts (i : I) (u v : V) (step : Before (layers c) i u v) : Before paths i u v := by
      by_cases h : owner i = c
      · simpa [SourceAudit.BeforeIn, layers, h] using step
      · simp [SourceAudit.BeforeIn, layers, h] at step
    cases half
    · intro j size
      exact ⟨fun b => (admitted size).false (b.mapPaths id Function.injective_id lifts)⟩
    · intro j size b earlier
      exact admitted size (b.mapPaths id Function.injective_id lifts) earlier
  · intro i j
    exact encode.injective.eq_iff.trans ConnectedComponent.eq
  · intro i v on
    refine ⟨label v, ?_, ?_⟩
    · change v ∈ activeListVertices (layers (label v))
      rw [activeLabels]
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr on⟩, rfl⟩
    · intro c here
      rw [activeLabels] at here
      exact (mem_filter.mp here).2.symm
  · simp_rw [activeRows]
    exact (card_eq_sum_card_fiberwise (f := owner) (t := univ) (by simp)).symm
  · simp_rw [activeLabels]
    exact (card_eq_sum_card_fiberwise (f := label) (t := univ) (by simp)).symm
  · rw [sum_comm]
    simp [layers, apply_ite List.length, sum_ite_eq]


/-- Refine every outer layer independently by incidence connectivity.
The new layer index records both the old layer and its component. This
preserves the occupied row and label copy totals across the family. -/
theorem exists_incidence_component_refinement {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    [LinearOrder I] [LinearOrder V] (paths : C → I → List V)
    {half : Bool} {k : ℕ} (admitted : ∀ c, localOrderAdmissible half k (paths c)) :
    ∃ sizes : C → ℕ, ∃ owner : ∀ c, I → Fin (sizes c), ∃ layers : (Σ c, Fin (sizes c)) → I → List V,
      (∀ c a i, layers ⟨c, a⟩ i = if owner c i = a then paths c i else []) ∧
      (∀ a, localOrderAdmissible half k (layers a)) ∧
      (∀ c i j, owner c i = owner c j ↔ (pathIncidenceGraph (paths c)).Reachable (.inl i) (.inl j)) ∧
      (∀ c i v, v ∈ paths c i → ∃! a, v ∈ activeListVertices (layers ⟨c, a⟩)) ∧
      (∑ a, (activeListIndices (layers a)).card) = ∑ c, (activeListIndices (paths c)).card ∧
      (∑ a, (activeListVertices (layers a)).card) = ∑ c, (activeListVertices (paths c)).card ∧
      (∑ a, ∑ i, (layers a i).length) = ∑ c, ∑ i, (paths c i).length := by
  classical
  choose sizes owner pieces whole valid related unique rowCount labelCount mass
    using fun c => exists_incidence_component_layers (paths c) (admitted c)
  let layers (tag : Σ c, Fin (sizes c)) := pieces tag.1 tag.2
  refine ⟨sizes, owner, layers, whole, fun a => valid a.1 a.2, related, unique, ?_, ?_, ?_⟩
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl (fun c _ => rowCount c)
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl (fun c _ => labelCount c)
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl (fun c _ => mass c)

end OnlineReachabilityPreservers
