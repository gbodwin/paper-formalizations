import GreedyShortcuts.ChainRankAvoidanceBudget

/-! The exact long-demand witnesses in different cut/strip cells are
distinct. Narrow cuts are counted inside a single original cone. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset DirectedPaths

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

theorem rootHeadCone_card_le_labels (s t : V) :
    (T.rootHeadCone s t).card ≤ Fintype.card I :=
  Finset.card_image_le.trans
    ((Finset.card_le_card (T.coneChains_subset s t)).trans (T.sourceChains_card s))

theorem count_wide_rootRankCuts_le (H : Finset (V × V)) (s t : V)
    (ranks : Finset ℕ) (width : ℕ) :
    (ranks.filter (fun i => width < (T.rootRankCut H s t i).card)).card ≤
      (T.rootHeadCone s t).card / (width+1) := by
  let wide := ranks.filter (fun i => width < (T.rootRankCut H s t i).card)
  have h := T.rootRankCuts_card_sum_le H s t wide
  apply (Nat.le_div_iff_mul_le (by omega : 0 < width+1)).mpr
  calc
    _ = ∑ _ ∈ wide, (width+1) := by
      change wide.card*(width+1) = _
      simp
    _ ≤ ∑ i ∈ wide, (T.rootRankCut H s t i).card := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    _ ≤ _ := h

noncomputable def longPairsInRootCone (H : Finset (V × V)) (s t : V) (R : ℕ) :
    Finset (V × V) := by
  classical
  let C := T.rootHeadCone s t
  exact T.important.filter (fun p => p.1 ∈ C ∧ p.2 ∈ C ∧ R < T.distance H p.1 p.2)

/-- If the explicit logarithmic test fails in every cut/strip cell,
each cell supplies a different long important demand. -/
theorem count_long_pairs_of_disjoint_strips {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (ht : (s,t) ∈ T.important) (ranks : Finset ℕ) (strips : Finset (ℕ × ℕ))
    {R q : ℕ} (hR : 0 < R) (hq : 0 < q)
    (hdis : (strips : Set (ℕ × ℕ)).PairwiseDisjoint (fun interval => Set.Ioc interval.1 interval.2))
    (hstrip : ∀ i ∈ ranks, ∀ ab ∈ strips,
      0 < i ∧ i ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ T.distance H s t ∧
      q ≤ (ab.2 - ab.1 - 1) / R ∧
      Real.log (T.rootHeadCone s t).card <
        ((↑((ab.2 - ab.1 - 1) / R - q + 1) : ℝ) * q) /
          (T.rootRankCut H s t i).card) :
    ranks.card * strips.card ≤ (T.longPairsInRootCone H s t R).card := by
  classical
  let grid := ranks ×ˢ strips
  have hwit (cell : ↥grid) : ∃ p : V × V,
      p.1 ∈ T.rootRankCut H s t cell.1.1 ∧
      T.distance H s p.2 ∈ Set.Ioc cell.1.2.1 cell.1.2.2 ∧
      p ∈ T.longPairsInRootCone H s t R := by
    obtain ⟨hi,hab⟩ := Finset.mem_product.mp cell.2
    obtain ⟨hi0,hibase,hbase,htop,hq',hv⟩ := hstrip _ hi _ hab
    obtain ⟨u,hu,v,hv',hlo,hhi,hip,hd⟩ := T.root_strip_exists_long_of_log_violation hH ht
      _ _ _ R q hi0 hibase hR hbase htop hq hq' hv
    refine ⟨(u,v),hu,⟨(Nat.le_add_right _ _).trans_lt hlo,hhi⟩,?_⟩
    exact Finset.mem_filter.mpr ⟨hip,(Finset.mem_filter.mp hu).1,hv',hd⟩
  let witness (cell : ↥grid) := Classical.choose (hwit cell)
  have hspec (cell : ↥grid) :=
    Classical.choose_spec (hwit cell)
  have hsub : grid.attach.image witness ⊆ T.longPairsInRootCone H s t R := by
    intro uv huv
    obtain ⟨cell,_,rfl⟩ := Finset.mem_image.mp huv
    exact (hspec cell).2.2
  have hinj : Function.Injective witness := by
    intro p q he
    have hp : (witness p).1 ∈ T.rootRankCut H s t p.1.1 := (hspec p).1
    have hq' : (witness q).1 ∈ T.rootRankCut H s t q.1.1 := (hspec q).1
    apply Subtype.ext
    apply Prod.ext
    · exact (Finset.mem_filter.mp hp).2.symm.trans
        (by simpa only [he] using (Finset.mem_filter.mp hq').2)
    · by_contra hne
      have hpst := (Finset.mem_product.mp p.2).2
      have hqst := (Finset.mem_product.mp q.2).2
      have hx : T.distance H s (witness p).2 ∈ Set.Ioc p.1.2.1 p.1.2.2 := (hspec p).2.1
      have hy : T.distance H s (witness q).2 ∈ Set.Ioc q.1.2.1 q.1.2.2 := (hspec q).2.1
      rw [← he] at hy
      exact Set.disjoint_left.mp (hdis hpst hqst hne) hx hy
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj,Finset.card_attach,Finset.card_product] at hcard
  exact hcard

end GreedyShortcuts.ChainDistance.Context
