import LightEFTSpanners.CorrectedCompactSeed

/-! A pair of vertices can give weight to its smallest containing
laminar set. A repeated endpoint represents a singleton. Ownership
is only used in the proof of iterative-rounding progress. -/
namespace LightEFTSpanners.HalfSupport
open Finset
variable {U : Type*} [DecidableEq U]

def Compatible (S T : Finset U) : Prop := S ⊆ T ∨ T ⊆ S ∨ Disjoint S T

def Laminar (L : Finset (Finset U)) :=
  ∀ S ∈ L, ∀ T ∈ L, Compatible S T

def Owns (L : Finset (Finset U)) (S : Finset U) (u v : U) : Prop :=
  u ∈ S ∧ v ∈ S ∧ ∀ T ∈ L, u ∈ T → v ∈ T → S ⊆ T

attribute [local instance] Classical.propDecidable

noncomputable def mark (p : Prop) : ℚ := if p then 1 else 0
noncomputable def owner (L : Finset (Finset U)) (S : Finset U) (u v : U) :=
  mark (Owns L S u v)

def below (L : Finset (Finset U)) (S : Finset U) := L.filter fun T => T ⊆ S

variable {L : Finset (Finset U)} {S T : Finset U} {u v : U}

omit [DecidableEq U] in
theorem owner_nonneg : 0 ≤ owner L S u v := by
  unfold owner mark
  split <;> norm_num

omit [DecidableEq U] in
theorem owner_unique (hs : S ∈ L) (ht : T ∈ L)
    (h : Owns L S u v) (g : Owns L T u v) : S = T :=
  Subset.antisymm (h.2.2 _ ht g.1 g.2.1) (g.2.2 _ hs h.1 h.2.1)

theorem has_owner (hl : Laminar L) (hs : S ∈ L) (hu : u ∈ S) (hv : v ∈ S) :
    ∃ T ∈ L, Owns L T u v := by
  let C := L.filter fun T => u ∈ T ∧ v ∈ T
  obtain ⟨T,ht,hmin⟩ := exists_min_image C Finset.card ⟨S,mem_filter.mpr ⟨hs,hu,hv⟩⟩
  obtain ⟨ht',htu,htv⟩ := mem_filter.mp ht
  refine ⟨T,ht',htu,htv,fun R hr hru hrv => ?_⟩
  rcases hl T ht' R hr with h | h | h
  · exact h
  · exact (eq_of_subset_of_card_le h (hmin R (mem_filter.mpr ⟨hr,hru,hrv⟩))).ge
  · exact False.elim (disjoint_left.mp h htu hru)

omit [DecidableEq U] in
theorem owners_sum (L D : Finset (Finset U)) (hd : D ⊆ L) (u v : U) :
    ∑ T ∈ D, owner L T u v = mark (∃ T ∈ D, Owns L T u v) := by
  by_cases h : ∃ T ∈ D, Owns L T u v
  · obtain ⟨T,ht,hT⟩ := h
    rw [sum_eq_single_of_mem T ht]
    · simp only [owner,mark,hT,ite_true]
      exact (ite_eq_left (show ∃ T ∈ D, Owns L T u v from ⟨T,ht,hT⟩)).symm
    · intro R hr hn
      exact ite_eq_right fun h => hn (owner_unique (hd hr) (hd ht) h hT)
  · rw [show mark (∃ T ∈ D, Owns L T u v) = 0 from ite_eq_right h]
    exact sum_eq_zero fun T ht => ite_eq_right fun hT => h ⟨T,ht,hT⟩

theorem owner_subtree (hl : Laminar L) (hs : S ∈ L) (u v : U) :
    ∑ T ∈ below L S, owner L T u v = mark (u ∈ S ∧ v ∈ S) := by
  rw [owners_sum L (below L S) (filter_subset _ _)]
  apply congrArg mark
  apply propext
  constructor
  · rintro ⟨T,ht,h⟩
    exact ⟨(mem_filter.mp ht).2 h.1,(mem_filter.mp ht).2 h.2.1⟩
  · rintro ⟨hu,hv⟩
    obtain ⟨T,ht,h⟩ := has_owner hl hs hu hv
    exact ⟨T,mem_filter.mpr ⟨ht,h.2.2 S hs hu hv⟩,h⟩

end LightEFTSpanners.HalfSupport
