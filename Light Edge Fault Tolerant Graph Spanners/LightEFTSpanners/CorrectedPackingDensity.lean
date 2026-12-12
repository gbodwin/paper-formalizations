import LightEFTSpanners.CorrectedPackingBlock

/-! A forest has fewer edges than vertices on every nonempty ground
set containing its endpoints. Split along a cut witnessing independence
of any chosen edge. A total assignment therefore has a low-degree end. -/
namespace LightEFTSpanners.Pack
open Finset HalfSupport
variable {V E : Type*} [DecidableEq V] [DecidableEq E] {k : ℕ}
  {G : Net V E} {D T : Finset E} {p : Paint E k}

def Within (G : Net V E) (T : Finset E) (X : Finset V) :=
  ∀ e ∈ T, (G e).1 ∈ X ∧ (G e).2 ∈ X

theorem forest_size (T : Finset E) (X : Finset V) (h : Forest G T)
    (hx : Within G T X) (hne : X.Nonempty) : T.card < X.card := by
  induction T using Finset.strongInductionOn generalizing X
  rename_i T ih
  by_cases ht : T.Nonempty
  · obtain ⟨e,he⟩ := ht
    obtain ⟨S,hs,hS⟩ := fails_span (h e he)
    obtain ⟨ha,hb⟩ := hx e he
    have h1 : (X ∩ S).Nonempty := by
      rcases hs with h | h
      · exact ⟨_,mem_inter.mpr ⟨ha,h.1⟩⟩
      · exact ⟨_,mem_inter.mpr ⟨hb,h.1⟩⟩
    have h2 : (X \ S).Nonempty := by
      rcases hs with h | h
      · exact ⟨_,mem_sdiff.mpr ⟨hb,h.2⟩⟩
      · exact ⟨_,mem_sdiff.mpr ⟨ha,h.2⟩⟩
    let F := T.erase e
    let A := F.filter fun f => (G f).1 ∈ S
    let B := F.filter fun f => (G f).1 ∉ S
    have hA : A ⊂ T := Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) (erase_ssubset he)
    have hB : B ⊂ T := Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) (erase_ssubset he)
    have hxa : Within G A (X ∩ S) := by
      intro f hf
      obtain ⟨hfa,hfs⟩ := mem_filter.mp hf
      have hv : (G f).2 ∈ S := by
        by_contra hn
        exact hS f hfa (Or.inl ⟨hfs,hn⟩)
      obtain ⟨hu,hw⟩ := hx f (hA.subset hf)
      exact ⟨mem_inter.mpr ⟨hu,hfs⟩,mem_inter.mpr ⟨hw,hv⟩⟩
    have hxb : Within G B (X \ S) := by
      intro f hf
      obtain ⟨hfa,hfs⟩ := mem_filter.mp hf
      have hv : (G f).2 ∉ S := fun hm => hS f hfa (Or.inr ⟨hm,hfs⟩)
      obtain ⟨hu,hw⟩ := hx f (hB.subset hf)
      exact ⟨mem_sdiff.mpr ⟨hu,hfs⟩,mem_sdiff.mpr ⟨hw,hv⟩⟩
    have hca := ih _ hA _ (h.subset hA.subset) hxa h1
    have hcb := ih _ hB _ (h.subset hB.subset) hxb h2
    have hc : A.card + B.card = F.card := card_filter_add_card_filter_not _
    have he' : F.card + 1 = T.card := card_erase_add_one he
    have hh := card_sdiff_add_card_inter X S
    omega
  · rw [not_nonempty_iff_eq_empty.mp ht,card_empty]
    exact card_pos.mpr hne

def ground (G : Net V E) (D : Finset E) :=
  D.image (fun e => (G e).1) ∪ D.image (fun e => (G e).2)

theorem total_sparse (h : Sound G D p)
    (ht : ∀ e ∈ D, ∃ i, e ∈ p.tree i) (hd : D.Nonempty) (hk : 0 < k) :
    D.card < k*(ground G D).card := by
  obtain ⟨e,he⟩ := hd
  have hx : Within G D (ground G D) :=
    fun f hf => ⟨mem_union_left _ (mem_image_of_mem _ hf),mem_union_right _ (mem_image_of_mem _ hf)⟩
  have hne : (ground G D).Nonempty := ⟨_,(hx e he).1⟩
  have hle : D ⊆ univ.biUnion p.tree := by
    intro f hf
    obtain ⟨i,hi⟩ := ht f hf
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have hlt (i) : (p.tree i).card < (ground G D).card :=
    forest_size _ _ (h.forest i) (fun f hf => hx f (h.sub i hf)) hne
  have hs : ∑ i, (p.tree i).card < ∑ _i : Fin k, (ground G D).card :=
    sum_lt_sum (fun i _ => (hlt i).le) ⟨⟨0,hk⟩,mem_univ _,hlt _⟩
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  exact ((card_le_card hle).trans card_biUnion_le).trans_lt hs

end LightEFTSpanners.Pack
