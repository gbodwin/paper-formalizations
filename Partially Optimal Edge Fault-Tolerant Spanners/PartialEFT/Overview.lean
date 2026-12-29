import PartialEFT.Algorithms
import PartialEFT.Regular

namespace PartialEFT.Graph
open Finset
open scoped ENNReal
noncomputable section
variable {V E : Type} [LinearOrder E] {G : Graph V E} {w : E → ℝ≥0∞}
  {D : Finset E} {e : E} {r f : ℕ}

/-- L281–282 compares the current output with the entire surviving input. -/
def overviewTest (G : Graph V E) (w : E → ℝ≥0∞) (D : Finset E) (f r : ℕ)
    (H : Finset E) (e : E) :=
  ∃ F ⊆ D, F.card ≤ f ∧
    r * G.dist w (D \ F) (G.left e) (G.right e) < G.dist w (H \ F) (G.left e) (G.right e)

/-- All earlier input edges have already acquired their stretch guarantee. -/
theorem prefix_bound (hw : Monotone w) (hr : 0 < r) (F : Finset E) (hf : F.card ≤ f)
    (e : E) (x y : V) :
    G.dist w (early (greedy (G.test₁ w f r) D) e \ F) x y ≤
    r * G.dist w (early D e \ F) x y := by
  let H := greedy (G.test₁ w f r) D
  apply scale hr
  intro d h s t l
  obtain ⟨m,ne⟩ := mem_sdiff.mp h
  obtain ⟨i,j⟩ := mem_filter.mp m
  by_cases keep : d ∈ H
  · exact (edge l (mem_sdiff.mpr ⟨mem_filter.mpr ⟨keep,j⟩,ne⟩)).trans
      (le_mul_of_one_le_left bot_le (by exact_mod_cast hr))
  have inc : early H d ⊆ early H e := by
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,lt_trans (mem_filter.mp ha).2 j⟩
  apply le_trans (dist_mono (sdiff_subset_sdiff inc (Subset.refl F)))
  exact (exact_spec G hw f r).no _ _ (fun _ z => (mem_filter.mp z).2)
    (mt ((greedy_spec (G.test₁ w f r) D).2 d i).mpr keep) F hf s t l

/-- The two descriptions select exactly the same edges. A route cheaper
than the current edge consists exclusively of earlier edges. -/
theorem overview_iff (hw : Monotone w) (hr : 0 < r) (he : e ∈ D) :
    e ∈ greedy (G.test₁ w f r) D ↔
    G.overviewTest w D f r (early (greedy (G.test₁ w f r) D) e) e := by
  let H := greedy (G.test₁ w f r) D
  let P := early H e
  have spec := greedy_spec (G.test₁ w f r) D
  have l : G.Link e (G.left e) (G.right e) := Or.inl ⟨rfl,rfl⟩
  rw [spec.2 e he]
  constructor
  · rintro ⟨F,sub,hf,gt⟩
    have ne : e ∉ F := fun h => lt_irrefl e (mem_filter.mp (sub h)).2
    refine ⟨F,sub.trans ((filter_subset _ _).trans spec.1),hf,?_⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (edge l (mem_sdiff.mpr ⟨he,ne⟩)) bot_le) gt
  rintro ⟨F,_,hf,gt⟩
  by_contra skip
  have bound : G.dist w (P \ F) (G.left e) (G.right e) ≤ r*w e :=
    (exact_spec G hw f r).no P e (fun _ h => (mem_filter.mp h).2) skip F hf _ _ l
  apply gt.not_ge
  unfold dist
  rw [ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.mpr hr.ne') (ENNReal.natCast_ne_top r)]
  apply le_iInf
  rintro ⟨p,walk,edges⟩
  change G.dist w (P \ F) _ _ ≤ r * cost w p
  by_cases c : w e ≤ cost w p
  · exact bound.trans (mul_le_mul_of_nonneg_left c bot_le)
  apply le_trans (prefix_bound (D := D) hw hr F hf e _ _)
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply route
  refine ⟨walk,fun d hd => ?_⟩
  obtain ⟨dD,survives⟩ := mem_sdiff.mp (edges d hd)
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨dD,?_⟩,survives⟩
  exact lt_of_not_ge fun h => c ((hw h).trans (List.le_sum_of_mem (List.mem_map_of_mem hd)))


/-- Running the distance-based test from the overview gives the same final
subgraph. A least differing input edge would have identical prefixes. -/
theorem same_scan (G : Graph V E) (hw : Monotone w) (hr : 0 < r) (D : Finset E) (f : ℕ) :
    greedy (G.overviewTest w D f r) D = greedy (G.test₁ w f r) D := by
  let H := greedy (G.overviewTest w D f r) D
  let J := greedy (G.test₁ w f r) D
  have hs := greedy_spec (G.overviewTest w D f r) D
  have js := greedy_spec (G.test₁ w f r) D
  let bad := D.filter (fun e => ¬ (e ∈ H ↔ e ∈ J))
  have no : ¬bad.Nonempty := by
    intro nonempty
    let z := bad.min' nonempty
    obtain ⟨zd,diff⟩ := mem_filter.mp (bad.min'_mem nonempty)
    have pref : early H z = early J z := by
      ext x
      simp only [early,mem_filter]
      by_cases lt : x < z
      · have eq : x ∈ H ↔ x ∈ J := by
          by_cases xd : x ∈ D
          · by_contra h
            exact lt.not_ge (bad.min'_le x (mem_filter.mpr ⟨xd,h⟩))
          exact iff_of_false (fun h => xd (hs.1 h)) (fun h => xd (js.1 h))
        rw [eq]
      simp [lt]
    apply diff
    exact (hs.2 _ zd).trans (pref ▸ (overview_iff (G := G) (f := f) hw hr zd).symm)
  ext x
  by_cases xd : x ∈ D
  · by_contra h
    exact no ⟨x,mem_filter.mpr ⟨xd,h⟩⟩
  exact iff_of_false (fun h => xd (hs.1 h)) (fun h => xd (js.1 h))


/-- The example at L285, in cyclic order 0--1--2--0. -/
def threeCycle : Graph (Fin 3) (Fin 3) where
  left i := i
  right i := ([1,2,0] : List (Fin 3)).get i
  loopless := by decide
  simple := by decide

theorem triangle_survives {k : ℕ} (hk : 0 < k) :
    greedy (threeCycle.test₁ (fun _ => 1) 1 (2*k-1)) univ = univ := by
  have bound : ∀ e : Fin 3,
      ∃ S : Finset (Fin 3), S ⊆ univ ∧ S.card ≤ 1+1 ∧
        ∀ d ∈ (univ : Finset (Fin 3)), ∀ t, threeCycle.Link d (threeCycle.left e) t → d ∈ S := by
    intro e
    refine ⟨univ.filter (fun d => threeCycle.left d = threeCycle.left e ∨
      threeCycle.right d = threeCycle.left e),filter_subset _ _,?_,?_⟩
    · revert e
      decide
    intro d mem t link
    exact mem_filter.mpr ⟨mem,link.imp And.left And.right⟩
  exact isolate (threeCycle.lemma31 (w := fun _ => 1) (fun _ _ _ => le_rfl) 1 hk univ).1 (fun e _ => bound e)

end
end PartialEFT.Graph
