import OnlineReachabilityPreservers.QuillKeys

/-! Spend some of the cover budget on individual path and vertex labels. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Quill
open Finset Corner
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B i j t C M : ℕ} {rows : Family n p} {S : Finset (Point n p)}
variable {e : Point n p} {D T R : Mask n p}

def singles (D : Mask n p) : Finset (Mask n p) :=
  D.1.image (fun x => ({x},∅)) ∪ D.2.image (fun y => (∅,{y}))

theorem alone (m : T ∈ singles D) : width T = 1 := by
  rcases mem_union.mp m with m|m <;> obtain ⟨x,_,rfl⟩ := mem_image.mp m <;> simp [width]

theorem other (h : Away e D) (m : T ∈ singles D) : Away e T := by
  rcases mem_union.mp m with m|m
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    have ne : e.1 ≠ x := fun he => h.1 (he.symm ▸ hx)
    simp [Away,ne]
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp m
    have ne : e.2 ≠ y := fun he => h.2 (he.symm ▸ hy)
    simp [Away,ne]

theorem limit (D : Mask n p) : (singles D).card ≤ width D :=
  (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

def Clear (D R : Mask n p) : Prop := Disjoint R.1 D.1 ∧ Disjoint R.2 D.2

theorem clear_iff : Clear D R ↔ ∀ T ∈ singles D, ¬ T ≤ R := by
  constructor
  · intro h T m le
    rcases mem_union.mp m with m|m
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      exact disjoint_left.mp h.1 (le.1 (mem_singleton_self _)) hx
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp m
      exact disjoint_left.mp h.2 (le.2 (mem_singleton_self _)) hy
  · intro no
    exact ⟨disjoint_left.mpr fun x hx m =>
        no _ (mem_union_left _ (mem_image_of_mem _ m))
          ⟨singleton_subset_iff.mpr hx,empty_subset _⟩,
      disjoint_left.mpr fun y hy m =>
        no _ (mem_union_right _ (mem_image_of_mem _ m))
          ⟨empty_subset _,singleton_subset_iff.mpr hy⟩⟩

end OnlineReachabilityPreservers.Comparison.Quill
