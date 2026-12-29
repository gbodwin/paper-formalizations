import LightEFTSpanners.CorrectedLaminarRank

/-! For incompatible cuts S,T the two pairs of replacements are
compatible with T and preserve compatibility with every set that
was already compatible with both. -/
namespace LightEFTSpanners.HalfSupport
open Finset
variable {U : Type*} {S T R : Finset U}

theorem Compatible.symm (h : Compatible S T) : Compatible T S := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

theorem compatible_self (S : Finset U) : Compatible S S := Or.inl Subset.rfl

variable [DecidableEq U]
theorem compatible_inter (h : Compatible S R) (k : Compatible T R) :
    Compatible (S ∩ T) R := by
  rcases h with h | h | h
  · exact Or.inl ((inter_subset_left).trans h)
  · rcases k with k | k | k
    · exact Or.inl ((inter_subset_right).trans k)
    · exact Or.inr (Or.inl (subset_inter h k))
    · exact Or.inr (Or.inr (k.mono_left inter_subset_right))
  · exact Or.inr (Or.inr (h.mono_left inter_subset_left))

theorem compatible_union (hst : ¬ Compatible S T) (h : Compatible S R) (k : Compatible T R) :
    Compatible (S ∪ T) R := by
  rcases h with h | h | h
  · rcases k with k | k | k
    · exact Or.inl (union_subset h k)
    · exact Or.inr (Or.inl (k.trans subset_union_right))
    · exact False.elim (hst (Or.inr (Or.inr (k.symm.mono_left h))))
  · exact Or.inr (Or.inl (h.trans subset_union_left))
  · rcases k with k | k | k
    · exact False.elim (hst (Or.inr (Or.inr (h.mono_right k))))
    · exact Or.inr (Or.inl (k.trans subset_union_right))
    · exact Or.inr (Or.inr (disjoint_union_left.mpr ⟨h,k⟩))

theorem compatible_diff (hst : ¬ Compatible S T) (h : Compatible S R) (k : Compatible T R) :
    Compatible (S \ T) R := by
  rcases h with h | h | h
  · exact Or.inl (sdiff_subset.trans h)
  · rcases k with k | k | k
    · exact False.elim (hst (Or.inr (Or.inl (k.trans h))))
    · exact Or.inr (Or.inr (disjoint_left.mpr fun _ h' hr => (mem_sdiff.mp h').2 (k hr)))
    · exact Or.inr (Or.inl fun _ hr => mem_sdiff.mpr ⟨h hr,disjoint_right.mp k hr⟩)
  · exact Or.inr (Or.inr (h.mono_left sdiff_subset))

def Replacement (S T R : Finset U) :=
  Compatible R T ∧ ∀ A, Compatible S A → Compatible T A → Compatible R A

theorem replacements (hst : ¬ Compatible S T) :
    (Replacement S T (S ∩ T) ∧ Replacement S T (S ∪ T)) ∧
    (Replacement S T (S \ T) ∧ Replacement S T (T \ S)) := by
  refine ⟨⟨⟨Or.inl inter_subset_right,fun _ => compatible_inter⟩,
    ⟨Or.inr (Or.inl subset_union_right),fun _ => compatible_union hst⟩⟩,
    ⟨⟨Or.inr (Or.inr ?_),fun _ => compatible_diff hst⟩,
      ⟨Or.inl sdiff_subset,fun _ h k => compatible_diff (mt Compatible.symm hst) k h⟩⟩⟩
  exact disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2

attribute [local instance] Classical.propDecidable
noncomputable def conflicts (L : Finset (Finset U)) (S : Finset U) :=
  L.filter fun A => ¬ Compatible S A

omit [DecidableEq U] in
theorem fewer {L : Finset (Finset U)} (hl : Laminar L) (ht : T ∈ L)
    (hst : ¬ Compatible S T) (hr : Replacement S T R) :
    (conflicts L R).card < (conflicts L S).card := by
  apply card_lt_card
  constructor
  · intro A ha
    obtain ⟨hm,hn⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hm,fun hc => hn (hr.2 A hc (hl T ht A hm))⟩
  · intro h
    exact (mem_filter.mp (h (mem_filter.mpr ⟨ht,hst⟩))).2 hr.1

end LightEFTSpanners.HalfSupport
