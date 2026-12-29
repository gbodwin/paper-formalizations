import AllFaults

/-! Real approximation parameters index a family of finite rational jobs.
The job receives a rational stretch parameter and an encoded integer quota.
No computation with an exact arbitrary real oracle is assumed. -/
namespace LightEFTSpanners.Raw.Binary
open LightSpanners NativeWeighted.CorrectedIntro CorrectedRuntime
open scoped NNReal

theorem girth_antitone (n : ℕ) {g b : ℝ} (hg : 2 < g) (h : g ≤ b) :
    extremalLightness n b ≤ extremalLightness n g := by
  apply csSup_le (show (lightnessSpectrum n b).Nonempty from ⟨0, Or.inl rfl⟩)
  intro x hx
  apply le_csSup (lightnessSpectrum_bddAbove n hg)
  rcases hx with rfl | ⟨G,T,w,hn,hT,hw,hG,rfl⟩
  · exact Or.inl rfl
  refine Or.inr ⟨G,T,w,hn,hT,hw,?_,rfl⟩
  intro a p hp d hd
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (hw d (p.edges_subset_edgeSet hd)).le)
    (hG a p hp d hd)

noncomputable def quotaCode (D : ℝ) (f : ℕ) : ℚ := (⌊D*f⌋₊:ℚ)/f

theorem quota_exact (D : ℝ) {f : ℕ} (hf : 0 < f) :
    extra (quotaCode D f) f = ⌊D*f⌋₊ := by
  unfold extra quotaCode
  rw [div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]

theorem theorem13_real_parameters :
    ∃ p : Polynomial ℕ, ∀ E : ℝ, 0 < E →
      ∃ e : ℚ, E < (e:ℝ) ∧ (e:ℝ) < 2*E ∧
      ∀ n (xs : List (Row n)), Valid xs →
      ∀ (f k s : ℕ), 0 < f → 0 < k →
        let L := extremalLightness n ((1+E)*(2*k))
        let U := 9+2048/E*(n:ℝ)^((k:ℝ)⁻¹)
        let A := repaired xs f k s e 0
        (introStretch e k:ℝ) ≤ (1+4*E)*(2*k-1) ∧
        (Storage xs (2*f) f k s e 0 A ∧
          BitVerified xs (2*f) f k s e
            (min (2+factor f*(f:ℝ)*L) (2+factor f*(f:ℝ)*U))
            (p.eval (size xs f k s e 0)) A) ∧
        ∀ D : ℝ, 0 < D →
          let q := ⌊(2+D)*(f:ℝ)⌋₊
          let d := quotaCode D f
          let B := repaired xs f k s e d
          Storage xs q f k s e d B ∧
          BitVerified xs q f k s e
            (min (2+factor f*L/D) (2+factor f*U/D))
            (p.eval (size xs f k s e d)) B := by
  obtain ⟨p,hp⟩ := repaired_bits
  refine ⟨p,?_⟩
  intro E hE
  obtain ⟨e,he,h2e⟩ := exists_rat_btwn (show E < 2*E by linarith)
  have he' : 0 < e := by exact_mod_cast hE.trans he
  refine ⟨e,he,h2e,?_⟩
  intro n xs hv f k s hf hk L U A
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hg : 2 < (1+E)*(2*(k:ℝ)) := by nlinarith
  have hL : 0 ≤ L := extremalLightness_nonneg n hg
  have hle : extremalLightness n ((1+(e:ℝ))*(2*k)) ≤ L :=
    girth_antitone n hg (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hLU : L ≤ U := by
    let z : ℝ≥0 := ⟨E,hE.le⟩
    have hz : 0 < z := hE
    dsimp only [L]
    rw [← mul_assoc]
    exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans (extremal_envelope n hz hk)
  have hc : 0 < factor f := factor_pos
  refine ⟨?_,?_,?_⟩
  · have h : (introStretch e k:ℝ) ≤ (1+2*(e:ℝ))*(2*k-1) := by
      exact_mod_cast introStretch_le_twice he'.le hk
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · have h : 2+factor f*(f:ℝ)*L ≤ 2+factor f*(f:ℝ)*U :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hLU (by positivity))
    rw [min_eq_left h]
    have hb : 2*f+extra 0 f = 2*f := by simp [extra]
    have hs := repaired_storage (eta:=0) (s:=s) (k:=k) (eps:=e) hv hf
    have ha := hp n xs hv f k s e 0 hf hk he'
    rw [hb] at hs ha
    refine ⟨hs,ha _ ?_⟩
    rw [factor_eq hf]
    simpa [extra] using add_le_add (le_refl (2:ℝ))
      (mul_le_mul_of_nonneg_left hle (show 0 ≤ factor f*f by positivity))
  · intro D hD q d B
    have h : 2+factor f*L/D ≤ 2+factor f*U/D :=
      add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLU hc.le) hD.le)
    have hd : extra d f = ⌊D*f⌋₊ := quota_exact D hf
    have hq : q = 2*f+extra d f := by rw [hd]; exact rounded_fault_budget f hD.le
    rw [min_eq_left h,hq]
    refine ⟨repaired_storage hv hf,hp n xs hv f k s e d hf hk he' _ ?_⟩
    rw [factor_eq hf,hd]
    apply add_le_add le_rfl
    apply (div_le_div_iff₀ (by positivity) hD).mpr
    have hfloor : D*f ≤ ((⌊D*f⌋₊+1:ℕ):ℝ) := by
      push_cast
      exact (Nat.lt_floor_add_one _).le
    calc
      _ ≤ factor f*f*L*D := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (by positivity)) hD.le
      _ = factor f*L*(D*f) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfloor (by positivity)

end LightEFTSpanners.Raw.Binary
