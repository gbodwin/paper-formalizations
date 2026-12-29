import BodwinFlics.GeneralCycles

/-! §§2.2–2.4. Arbitrary k with the explicit finite cutoffs, before
the asymptotic choice of k or of the input girth family. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners Finset
attribute [local instance] Classical.propDecidable

variable {n N k s d : ℕ} (F : SimpleGraph (Fin n)) (h : 4*(k*s)*n ≤ N)

theorem general_retention (hk : 2 ≤ k) (hs : 3 ≤ s) (hg : HighGirth F (2*k-1))
    (hbip : ∃ b, TwoColored F b) (hd : ∀ i, F.degree i ≤ d) (hcut : Cutoffs k s n d) :
    ∃ ω : Experiment n k s,
      F.edgeFinset.card ≤ 2 * (retain (chordsOf h ω F) s (threshold k s)).card := by
  let inst : NeZero (k*s) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let E := ↥F.edgeFinset
  let bad : E → Finset (Experiment n k s) := fun e => lost F h e.val
  have hb (e : E) : 2 * (bad e).card ≤ Fintype.card (Experiment n k s) :=
    general_deletions hk hs hg hbip hd hcut h e.val e.property
  obtain ⟨ω,hω⟩ := some_good_assignment bad hb
  let K := univ \ deleted bad ω
  have hK : K.card ≤ (retain (chordsOf h ω F) s (threshold k s)).card := by
    apply card_le_card_of_injOn (fun e : E => liftEdge h ω e.val)
    · intro e he
      have hn := (mem_sdiff.mp he).2
      refine mem_retain.mpr ⟨mem_image.mpr ⟨e.val,e.property,rfl⟩,fun hh => hn ?_⟩
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
    · exact ((liftEdge_inj h ω).comp Subtype.val_injective).injOn
  have he : Fintype.card E = F.edgeFinset.card := Fintype.card_coe _
  rw [he] at hω
  unfold K at hK
  rw [card_sdiff_of_subset (subset_univ _),card_univ,he] at hK
  exact ⟨ω,by omega⟩

theorem general_construction (hk : 2 ≤ k) (hs : 3 ≤ s) (hg : HighGirth F (2*k-1))
    (hbip : ∃ b, TwoColored F b) (hd : ∀ i, F.degree i ≤ d) (hcut : Cutoffs k s n d)
    (hN : 3 ≤ N) (hgN : threshold k s < N) (hsize : 4*(k*s)*n ≤ N) :
    ∃ X : Input N, WeightedGirthAbove X.G X.w (threshold k s) ∧
      (F.edgeFinset.card:ℝ)*s ≤ 2*((N:ℝ)-1)*X.ratio X.G := by
  obtain ⟨ω,hω⟩ := general_retention F hsize hk hs hg hbip hd hcut
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hpos : 0 ≤ threshold k s := by unfold threshold; positivity
  rw [← chords_card hsize ω F] at hω
  obtain ⟨X,_,_,hw,hL⟩ := after_deletion hN (valid_chords hsize ω F) hs' hpos hgN
    (Subset.refl _) hω
  rw [chords_card] at hL
  exact ⟨X,hw,hL⟩

/-- Lemma 11. For any constant retained fraction ≥ 1/P, clearing the
(k−1)-th root gives the stated asymptotic dependence on N, k and s. -/
theorem lemma11_scale {P D R M : ℝ} (hk : 2 ≤ k) (hs : 3 ≤ s)
    (hn : 1 ≤ n) (hP : 0 ≤ P) (hD : 0 ≤ D) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hden : (n:ℝ)^k ≤ D*M^(k-1))
    (hN : N = 4*(k*s)*n) (hL : M*s ≤ P*((N:ℝ)-1)*R) :
    (N:ℝ) ≤ D * P^(k-1) * (4*(k:ℝ))^k * s * R^(k-1) := by
  have hsn : 0 < (s:ℝ) := by positivity
  have hnn : 0 < (n:ℝ) := by positivity
  have hsize : (N:ℝ) = 4*((k:ℝ)*s)*n := by exact_mod_cast hN
  have he : M ≤ P*(4*(k:ℝ))*n*R := by
    apply (mul_le_mul_iff_left₀ hsn).mp
    calc
      M*s ≤ P*((N:ℝ)-1)*R := hL
      _ ≤ P*N*R := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_self _ zero_le_one) hP) hR
      _ = _ := by rw [hsize]; ring
  have hb : (n:ℝ) ≤ D * P^(k-1) * (4*(k:ℝ))^(k-1) * R^(k-1) := by
    apply (mul_le_mul_iff_left₀ (pow_pos hnn (k-1))).mp
    calc
      (n:ℝ) * (n:ℝ)^(k-1) = (n:ℝ)^k := by
        rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ k by omega)]
      _ ≤ D*M^(k-1) := hden
      _ ≤ D*(P*(4*(k:ℝ))*n*R)^(k-1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM he _) hD
      _ = _ := by simp only [mul_pow]; ring
  rw [hsize]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*((k:ℝ)*s))).trans
  rw [show (4*(k:ℝ))^k = (4*(k:ℝ))^(k-1)*(4*(k:ℝ)) by
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ k by omega)]]
  exact le_of_eq (by ring)

end BodwinFlics
