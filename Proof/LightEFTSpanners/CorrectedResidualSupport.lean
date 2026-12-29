import LightEFTSpanners.CorrectedResidualRows

/-! Restrict the relative cut LP to its positive unpurchased support.
A touched cut must attain the uncapped demand. An untouched cut stays
unchanged under all supported perturbations, even if it is a small cut. -/
namespace LightEFTSpanners.HalfSupport
noncomputable section
open SimpleGraph Finset SeedRounding ConnectivityCuts Raw
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {F D : Finset (Key n)} {x : Key n → ℚ}
attribute [local instance] Classical.propDecidable

theorem untouched {S : Finset (Fin n)}
    (hn : ¬ Touch (src D) (dst D) S) (y : D → ℚ) :
    row (src D) (dst D) y S = 0 := by
  apply sum_eq_zero
  intro i _
  have h : ¬ Cross S (src D i) (dst D i) := fun h => hn ⟨i,h⟩
  simp [mark,h]

theorem purchased_card (hf : F ⊆ G.edgeFinset) (S : Finset (Fin n)) :
    purchased F S = ((edges G ↑S ∩ F).card:ℚ) := by
  change row (src F) (dst F) (readOn F (fun _ => 1)) S = _
  rw [read_row]
  have he : edges G ↑S ∩ F = F.filter (Crosses ↑S) := by
    ext e
    simp only [edges,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hf h.1,h.2⟩,h.1⟩⟩
  rw [he]
  simp only [mark,mul_one,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem untouched_covered (hf : F ⊆ G.edgeFinset) (hx : Feasible (cuts G) k F x)
    (S : Finset (Fin n))
    (hn : ¬ Touch (src (active G F x)) (dst (active G F x)) S) :
    (min k (edges G ↑S).card:ℕ) ≤ purchased F S := by
  have h := hx.2 _ ⟨↑S,rfl⟩
  rwa [split_cut hf hx.1 S x (fun _ _ => rfl),untouched hn,add_zero] at h

theorem active_nonempty (hf : F ⊆ G.edgeFinset) (hx : Feasible (cuts G) k F x)
    (hn : ¬ Covers (cuts G) k F) : Nonempty ↥(active G F x) := by
  by_contra he
  apply hn
  rintro _ ⟨S,rfl⟩
  have h := untouched_covered hf hx S.toFinset (fun h => he ⟨h.choose⟩)
  rw [purchased_card hf,Set.coe_toFinset] at h
  exact Nat.cast_le.mp h

theorem reaches_full (hf : F ⊆ G.edgeFinset) (hx : Feasible (cuts G) k F x)
    (hsmall : ∀ i : active G F x, x i.val < 1) :
    Reaches (src (active G F x)) (dst (active G F x)) (purchased F) k
      (readOn (active G F x) x) := by
  rintro S ⟨i,hi⟩
  have he : i.val ∈ edges G ↑S :=
    mem_filter.mpr ⟨(mem_filter.mp i.property).1,(cross_key S i).mp hi⟩
  have hv : fraction F x i.val < 1 := by
    rw [fraction,ite_eq_right (mem_filter.mp i.property).2.1]
    exact hsmall i
  have hb (e) : fraction F x e ≤ 1 := by
    unfold fraction
    split
    · exact le_rfl
    · exact (hx.1 e).2
  have hlt : ∑ e ∈ edges G ↑S, fraction F x e < ∑ _e ∈ edges G ↑S, (1:ℚ) :=
    sum_lt_sum (fun e _ => hb e) ⟨_,he,hv⟩
  rw [sum_const,nsmul_eq_mul,mul_one] at hlt
  have h := hx.2 _ ⟨↑S,rfl⟩
  have hp : k ≤ (edges G ↑S).card := by
    by_contra! hs
    rw [min_eq_right hs.le] at h
    exact not_lt_of_ge h hlt
  rwa [min_eq_left hp,split_cut hf hx.1 S x (fun _ _ => rfl)] at h

theorem feasible_replace (hf : F ⊆ G.edgeFinset) (hx : Feasible (cuts G) k F x)
    (y : active G F x → ℚ) (hy : Box y)
    (hr : Reaches (src (active G F x)) (dst (active G F x)) (purchased F) k y) :
    Feasible (cuts G) k F (replaceOn (active G F x) x y) := by
  constructor
  · intro e
    unfold replaceOn
    split
    · exact hy _
    · exact hx.1 e
  · rintro _ ⟨S,rfl⟩
    rw [← S.coe_toFinset,split_cut hf hx.1 _ _ (by
      intro e he
      simp [replaceOn,he]),replace_read]
    by_cases hh : Touch (src (active G F x)) (dst (active G F x)) S.toFinset
    · exact (Nat.cast_le.mpr (min_le_left k _)).trans (hr _ hh)
    · rw [untouched hh,add_zero]
      exact untouched_covered hf hx _ hh

theorem extreme_active (hf : F ⊆ G.edgeFinset) (hx : Feasible (cuts G) k F x)
    (hv : Extreme (Feasible (cuts G) k F) x) :
    Extreme (fun y => Box y ∧
      Reaches (src (active G F x)) (dst (active G F x)) (purchased F) k y)
      (readOn (active G F x) x) := by
  intro y z hy hz hm i
  have hh := hv _ _ (feasible_replace hf hx y hy.1 hy.2)
    (feasible_replace hf hx z hz.1 hz.2) (by
      intro e
      by_cases he : e ∈ active G F x
      · simpa [replaceOn,readOn,he] using hm ⟨e,he⟩
      · simp [replaceOn,he,two_mul]) i.val
  simpa [replaceOn,readOn,i.property] using hh

end
end LightEFTSpanners.HalfSupport
