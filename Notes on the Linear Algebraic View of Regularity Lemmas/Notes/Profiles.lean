import Notes.Selection
noncomputable section
namespace Notes.ContinuousCase
open MeasureTheory Filter Set
open scoped Classical unitInterval Topology

def cap (u : Cell) (s : Set I) : Cell :=
  if h : MeasurableSet s then ⟨s ∩ u.val,h.inter u.property⟩ else ⟨∅,MeasurableSet.empty⟩

theorem cap_sub (u : Cell) (s : Set I) : (cap u s).val ⊆ u.val := by
  unfold cap
  split
  · exact inter_subset_right
  · exact empty_subset _

theorem cap_val (u : Cell) {s : Set I} (hs : MeasurableSet s) :
    (cap u s).val = s ∩ u.val := by simp [cap,hs]

def subbox (p : Block) (s t : Set I) : Block := (cap p.1 s,cap p.2 t)

def value (R : H) (p : Block) (s t : Set I) := inner ℝ (ind (subbox p s t)) R

theorem rectangle_integral (R : H) (q : Block) :
    inner ℝ (ind q) R = ∫ z in region q, R z := L2.inner_indicatorConstLp_one _ _ _

theorem regular_of (R : H) (b : Set I → Block)
    (hu : ∀ s t, MeasurableSet s → MeasurableSet t →
      region (b (s ∪ t)) = region (b s) ∪ region (b t))
    (hi : ∀ s t, MeasurableSet s → MeasurableSet t →
      region (b (s ∩ t)) = region (b s) ∩ region (b t))
    (hd : ∀ s t, MeasurableSet s → MeasurableSet t → s ⊆ t →
      volume.real (region (b t) \ region (b s)) ≤ volume.real (t \ s)) :
    Regular (fun s => inner ℝ (ind (b s)) R) ‖R‖ where
  bound s _ := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (ind_bound _))
  modular s t hs ht := by
    have hint (z : Set (I × I)) : IntegrableOn R z volume :=
      integrableOn_Lp_of_measure_ne_top R (by norm_num) (measure_ne_top _ _)
    simp only [rectangle_integral,hu s t hs ht,hi s t hs ht]
    have eq := setIntegral_sdiff (meas (b s)) (hint (region (b s) ∪ region (b t))) subset_union_left
    rw [union_sdiff_left] at eq
    have eq' := setIntegral_sdiff ((meas (b s)).inter (meas (b t))) (hint (region (b t))) inter_subset_right
    rw [sdiff_inter_self_eq_sdiff] at eq'
    linarith
  control s t hs ht hst := by
    have hsub : region (b s) ⊆ region (b t) := by
      rw [← inter_eq_self_of_subset_left hst]
      exact (hi _ _ hs ht).subset.trans inter_subset_right
    have hsq : ‖ind (b s) - ind (b t)‖^2 ≤ volume.real t - volume.real s := by
      rw [norm_sub_sq_real,ind_sq,ind_sq,ind_dot,inter_eq_self_of_subset_left hsub]
      have h := hd s t hs ht hst
      rw [measureReal_sdiff hsub (meas _),measureReal_sdiff hst hs] at h
      linarith
    rw [← inner_sub_left,← Real.norm_eq_abs]
    apply (norm_inner_le_norm _ _).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt hsq)) (norm_nonneg _)

theorem left_regular (R : H) (p : Block) (t : Set I) :
    Regular (fun s => value R p s t) ‖R‖ := by
  apply regular_of R (fun s => subbox p s t)
  · intro u v hu hv
    simp only [region,subbox,cap_val _ (hu.union hv),cap_val _ hu,cap_val _ hv,
      union_inter_distrib_right,union_prod]
  · intro u v hu hv
    simp only [region,subbox,cap_val _ (hu.inter hv),cap_val _ hu,cap_val _ hv]
    rw [inter_inter_distrib_right,inter_prod]
  · intro u v hu hv _
    apply le_trans (b := volume.real ((v \ u) ×ˢ (univ : Set I)))
    · refine measureReal_mono ?_
      simp only [region,subbox,cap_val _ hu,cap_val _ hv]
      exact fun z hz => ⟨⟨hz.1.1.1,fun h => hz.2 ⟨⟨h,hz.1.1.2⟩,hz.1.2⟩⟩,mem_univ _⟩
    · rw [Measure.volume_eq_prod,measureReal_prod_prod,probReal_univ,mul_one]

theorem right_regular (R : H) (p : Block) (s : Set I) :
    Regular (value R p s) ‖R‖ := by
  apply regular_of R (subbox p s)
  · intro u v hu hv
    simp only [region,subbox,cap_val _ (hu.union hv),cap_val _ hu,cap_val _ hv,
      union_inter_distrib_right,prod_union]
  · intro u v hu hv
    simp only [region,subbox,cap_val _ (hu.inter hv),cap_val _ hu,cap_val _ hv]
    rw [inter_inter_distrib_right,prod_inter]
  · intro u v hu hv _
    apply le_trans (b := volume.real ((univ : Set I) ×ˢ (v \ u)))
    · refine measureReal_mono ?_
      simp only [region,subbox,cap_val _ hu,cap_val _ hv]
      exact fun z hz => ⟨mem_univ _,hz.1.2.1,fun h => hz.2 ⟨hz.1.1,h,hz.1.2.2⟩⟩
    · rw [Measure.volume_eq_prod,measureReal_prod_prod,probReal_univ,one_mul]

end Notes.ContinuousCase
